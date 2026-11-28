#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
PyTerm Games - a friendly Python terminal with a built-in arcade.

Shell commands
  help                  show the command list
  games                 list all built-in games
  play <game>           start a game (just typing the game's name also works)
  run <command>         run a PowerShell command (falls back to sh on Linux/macOS)
  google <query>        search Google in your default browser
  catfacts [count]      print random cat facts from a list of 1000
  ls / dir              list files
  cd <folder> / pwd     change / show the current folder
  echo, date, time, whoami, history, clear, about, exit

Games (16): guess, rock-paper-scissors, ttt, hangman, wordle, 2048, snake, mines,
            c4, blackjack, memory, simon, ships, quiz, pig, hl

Works on Windows (PowerShell native), macOS and Linux.
Keep catfacts.txt in the same folder as this file for the full 1000 facts.
"""

import os
import sys
import re
import time
import random
import shlex
import shutil
import difflib
import getpass
import subprocess
import webbrowser
import urllib.parse
import datetime
from collections import deque

IS_WINDOWS = (os.name == "nt")
VERSION = "1.3.0"
_QUIT = ("q", "quit", "exit", "bye")

if IS_WINDOWS:
    os.system("")  # enable ANSI escape sequences on Windows 10+ terminals
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    import msvcrt
else:
    import select
    import termios
    import tty

USE_COLOR = sys.stdout.isatty()


# ------------------------------------------------------------------
# Color helpers
# ------------------------------------------------------------------
def C(text, code):
    return "\033[" + code + "m" + str(text) + "\033[0m" if USE_COLOR else str(text)

def bold(t):
    return C(t, "1")

def cyan(t):
    return C(t, "96")

def green(t):
    return C(t, "92")

def yellow(t):
    return C(t, "93")

def red(t):
    return C(t, "91")

def dim(t):
    return C(t, "90")


# ------------------------------------------------------------------
# Console helpers
# ------------------------------------------------------------------
def clear_screen():
    if USE_COLOR:
        sys.stdout.write("\x1b[2J\x1b[H")
        sys.stdout.flush()
    else:
        os.system("cls" if IS_WINDOWS else "clear")

def ask(prompt=""):
    """input() that turns EOF into a clean 'leave the game' signal."""
    try:
        return input(prompt)
    except EOFError:
        raise QuitGame()

class QuitGame(Exception):
    """Raised to leave a game and return to the shell."""


# ------------------------------------------------------------------
# Cross-platform single-key keyboard
# ------------------------------------------------------------------
if IS_WINDOWS:
    _WIN_ARROW = {"H": "up", "P": "down", "K": "left", "M": "right"}

    def _win_read_key():
        ch = msvcrt.getwch()
        if ch in ("\x00", "\xe0"):
            ext = msvcrt.getwch()
            return _WIN_ARROW.get(ext, ext.lower())
        if ch == "\r":
            return "enter"
        if ch == "\x1b":
            return "esc"
        if ch == "\x03":
            raise KeyboardInterrupt
        return ch.lower()

    def _posix_read_key(blocking):  # never used on Windows
        return None
else:
    def _posix_read_key(blocking):
        fd = sys.stdin.fileno()
        if blocking:
            data = os.read(fd, 1)
        else:
            r, _, _ = select.select([fd], [], [], 0)
            if not r:
                return None
            data = os.read(fd, 1)
        ch = data.decode("utf-8", "replace")
        if ch == "\x1b":
            r, _, _ = select.select([fd], [], [], 0.05)
            if r:
                rest = os.read(fd, 2).decode("utf-8", "replace")
                seq = {"[A": "up", "[B": "down", "[C": "right", "[D": "left"}.get(rest)
                if seq:
                    return seq
            return "esc"
        if ch in ("\r", "\n"):
            return "enter"
        if ch == "\x03":
            raise KeyboardInterrupt
        if ch == "\x04":
            raise QuitGame()
        return ch.lower()

    def _win_read_key():  # never used on Unix
        return None

class RawKeys:
    """Read single keypresses (arrows/WASD). Falls back to line input without a TTY."""

    def __init__(self):
        self.active = False
        self._fd = None
        self._old = None

    def __enter__(self):
        if IS_WINDOWS:
            self.active = True
        elif sys.stdin.isatty():
            try:
                self._fd = sys.stdin.fileno()
                self._old = termios.tcgetattr(self._fd)
                tty.setraw(self._fd)
                self.active = True
            except Exception:
                self.active = False
        return self

    def __exit__(self, *exc):
        if self._old is not None:
            termios.tcsetattr(self._fd, termios.TCSADRAIN, self._old)
            self._old = None
        return False

    def read_key(self, blocking=True):
        if not self.active:
            # Non-interactive or exotic terminal: read whole lines instead.
            try:
                line = input("").strip().lower()
            except EOFError:
                raise QuitGame()
            if line in ("quit", "exit", "bye"):
                return "q"
            if line in ("up", "down", "left", "right"):
                return line
            return line[:1]
        if IS_WINDOWS:
            if not blocking and not msvcrt.kbhit():
                return None
            return _win_read_key()
        return _posix_read_key(blocking)


# ------------------------------------------------------------------
# Game registry
# ------------------------------------------------------------------
GAMES = {}

def game(key, desc, aliases=()):
    def deco(fn):
        GAMES[key] = {"desc": desc, "fn": fn, "aliases": (key,) + tuple(aliases)}
        return fn
    return deco

def run_game(fn):
    print(dim("-" * 60))
    try:
        fn()
    except QuitGame:
        print(dim("\n[game exited - back to the shell]"))
    except KeyboardInterrupt:
        print(dim("\n[game interrupted - back to the shell]"))
    print(dim("-" * 60))

BANNER = r"""
  ____        _   _                   _____                   _             _
 |  _ \ _   _| |_| |__   ___  _ __   |_   _|__ _ __ _ __ ___ (_)_ __   __ _| |
 | |_) | | | | __| '_ \ / _ \| '_ \    | |/ _ \ '__| '_ ` _ \| | '_ \ / _` | |
 |  __/| |_| | |_| | | | (_) | | | |   | |  __/ |  | | | | | | | | | | (_| | |
 |_|    \__, |\__|_| |_|\___/|_| |_|   |_|\___|_|  |_| |_| |_|_|_| |_|\__,_|_|
        |___/
"""

STATE = {"history": []}


# ------------------------------------------------------------------
# Games: quick classics
# ------------------------------------------------------------------
@game("guess", "Guess the Number - find my secret number from 1 to 100", ("number", "guessnumber"))
def game_guess():
    print(bold(cyan("=== Guess the Number ===")) + dim(" - I picked a number from 1 to 100."))
    while True:
        secret = random.randint(1, 100)
        tries = 0
        while True:
            raw = ask("Your guess: ").strip().lower()
            if raw in _QUIT:
                return
            if not raw.isdigit() or not 1 <= int(raw) <= 100:
                print(red("Please enter a whole number from 1 to 100."))
                continue
            g = int(raw)
            tries += 1
            if g < secret:
                print("Too low.")
            elif g > secret:
                print("Too high.")
            else:
                print(green(f"Correct! You found {secret} in {tries} tries."))
                break
        if ask("Play again? [y/n]: ").strip().lower() in ("n", "no"):
            return


@game("Rock-paper-scissors", "Rock Paper Scissors - best of 5 against the CPU", ("rock-paper-scissors",))
def game_rps():
    print(bold(cyan("=== Rock Paper Scissors ===")) + dim(" - best of 5."))
    beats = {"r": "s", "p": "r", "s": "p"}
    name = {"r": "Rock", "p": "Paper", "s": "Scissors"}
    you = cpu = 0
    while True:
        raw = ask(f"[you {you} - {cpu} cpu] (r/p/s, q=quit): ").strip().lower()
        if raw in _QUIT:
            return
        if raw not in beats:
            print(red("Please answer r, p or s."))
            continue
        c = random.choice("rps")
        print(f"CPU shows: {name[c]}")
        if raw == c:
            print(yellow("Tie!"))
        elif beats[raw] == c:
            you += 1
            print(green("You win the round!"))
        else:
            cpu += 1
            print(red("CPU wins the round."))
        if you == 3:
            print(green(bold("You win the match!")))
            return
        if cpu == 3:
            print(red(bold("CPU wins the match.")))
            return


# --- Tic-Tac-Toe with a perfect minimax AI ---
def _ttt_winner(b):
    lines = [(0, 1, 2), (3, 4, 5), (6, 7, 8),
             (0, 3, 6), (1, 4, 7), (2, 5, 8),
             (0, 4, 8), (2, 4, 6)]
    for a, c, d in lines:
        if b[a] != " " and b[a] == b[c] == b[d]:
            return b[a]
    if " " not in b:
        return "draw"
    return None

def _ttt_minimax(b, player):
    w = _ttt_winner(b)
    if w == "O":
        return 1
    if w == "X":
        return -1
    if w == "draw":
        return 0
    vals = []
    for i in range(9):
        if b[i] == " ":
            b[i] = player
            vals.append(_ttt_minimax(b, "O" if player == "X" else "X"))
            b[i] = " "
    return max(vals) if player == "O" else min(vals)

def _ttt_ai_move(b):
    best, move = -2, None
    for i in range(9):
        if b[i] == " ":
            b[i] = "O"
            v = _ttt_minimax(b, "X")
            b[i] = " "
            if v > best:
                best, move = v, i
    return move

def _ttt_draw(b):
    for r in range(3):
        print(" " + " | ".join(b[r * 3:(r + 1) * 3]))
        if r < 2:
            print("---+---+---")

@game("ttt", "Tic-Tac-Toe vs a perfect (unbeatable) AI", ("tictactoe",))
def game_ttt():
    print(bold(cyan("=== Tic-Tac-Toe ===")) + dim(" - you are X, cells are 1-9. The AI plays perfectly."))
    while True:
        b = [" "] * 9
        w = None
        while True:
            _ttt_draw(b)
            raw = ask("Your move (1-9, q=quit): ").strip().lower()
            if raw in _QUIT:
                return
            if not raw.isdigit() or not 1 <= int(raw) <= 9 or b[int(raw) - 1] != " ":
                print(red("Pick a free cell, 1-9."))
                continue
            b[int(raw) - 1] = "X"
            w = _ttt_winner(b)
            if w:
                break
            b[_ttt_ai_move(b)] = "O"
            w = _ttt_winner(b)
            if w:
                break
        _ttt_draw(b)
        if w == "X":
            print(green(bold("You win! Beating a perfect AI is theoretically impossible - impressive.")))
        elif w == "O":
            print(red("The AI wins. Classic."))
        else:
            print(yellow("Draw - that is the best possible result against a perfect AI."))
        if ask("Play again? [y/n]: ").strip().lower() in ("n", "no"):
            return


@game("hangman", "Hangman - guess the word one letter at a time", ())
def game_hangman():
    print(bold(cyan("=== Hangman ===")) + dim(" - 6 wrong guesses allowed."))
    while True:
        word, hint = random.choice(HANGMAN_WORDS)
        guessed, wrong = set(), []
        while True:
            print(HANGMAN_STAGES[min(len(wrong), 6)])
            shown = " ".join(c if c in guessed else "_" for c in word)
            print(f"Word: {shown}   ({hint})")
            if wrong:
                print("Wrong letters: " + " ".join(wrong))
            if all(c in guessed for c in word):
                print(green(bold(f"You got it: {word}!")))
                break
            if len(wrong) >= 6:
                print(red(f"Out of guesses! The word was '{word}'."))
                break
            g = ask("Letter: ").strip().lower()
            if g in _QUIT:
                return
            if len(g) == 1 and g.isalpha():
                if g in guessed or g in wrong:
                    print(yellow("Already guessed that letter."))
                    continue
                if g in word:
                    guessed.add(g)
                    print(green("Hit!"))
                else:
                    wrong.append(g)
                    print(red("Miss."))
            else:
                print(red("One letter at a time."))
        if ask("Play again? [y/n]: ").strip().lower() in ("n", "no"):
            return


# --- Wordle ---
def _wordle_feedback(guess, answer):
    res = ["B"] * 5
    counts = {}
    for i, ch in enumerate(answer):
        if guess[i] == ch:
            res[i] = "G"
        else:
            counts[ch] = counts.get(ch, 0) + 1
    for i, ch in enumerate(guess):
        if res[i] == "G":
            continue
        if counts.get(ch, 0) > 0:
            res[i] = "Y"
            counts[ch] -= 1
    return res

_WORDLE_MARK = {"G": "92", "Y": "93", "B": "90"}

def _wordle_row(guess, fb):
    parts = []
    for ch, m in zip(guess.upper(), fb):
        if USE_COLOR:
            parts.append(C(ch, _WORDLE_MARK[m]))
        else:
            parts.append(f"{ch}({m})")
    return " ".join(parts)

@game("wordle", "Wordle - find the 5-letter word in 6 tries", ())
def game_wordle():
    print(bold(cyan("=== Wordle ===")) + dim(" - 5-letter word, 6 tries. G=right spot, Y=wrong spot, B=absent."))
    answer = random.choice(WORDLE_WORDS)
    for rnd in range(1, 7):
        while True:
            g = ask(f"Guess {rnd}/6: ").strip().lower()
            if g in _QUIT:
                return
            if len(g) == 5 and g.isalpha():
                break
            print(red("Exactly 5 letters, please."))
        fb = _wordle_feedback(g, answer)
        print("  " + _wordle_row(g, fb))
        if g == answer:
            print(green(bold(f"Solved in {rnd}! The word was {answer.upper()}."))
                  )
            return
    print(red(f"Out of tries - the word was {answer.upper()}."))


# ------------------------------------------------------------------
# Games: keyboard arcade (2048, snake)
# ------------------------------------------------------------------
_G2_DIRMAP = {"w": "up", "a": "left", "s": "down", "d": "right",
              "up": "up", "down": "down", "left": "left", "right": "right"}

def _g2_slide(row):
    vals = [v for v in row if v]
    out, i, gain = [], 0, 0
    while i < len(vals):
        if i + 1 < len(vals) and vals[i] == vals[i + 1]:
            out.append(vals[i] * 2)
            gain += vals[i] * 2
            i += 2
        else:
            out.append(vals[i])
            i += 1
    return out + [0] * (4 - len(out)), gain

def _g2_move(grid, d):
    moved, gain = False, 0
    if d in ("left", "right"):
        for r in range(4):
            orig = grid[r]
            work = orig[::-1] if d == "right" else list(orig)
            new, g = _g2_slide(work)
            if d == "right":
                new = new[::-1]
            if new != orig:
                moved = True
            grid[r] = new
            gain += g
    else:
        for c in range(4):
            orig = [grid[r][c] for r in range(4)]
            work = orig[::-1] if d == "down" else list(orig)
            new, g = _g2_slide(work)
            if d == "down":
                new = new[::-1]
            for r in range(4):
                grid[r][c] = new[r]
            if new != orig:
                moved = True
            gain += g
    return moved, gain

def _g2_add_tile(grid):
    empty = [(r, c) for r in range(4) for c in range(4) if grid[r][c] == 0]
    if empty:
        r, c = random.choice(empty)
        grid[r][c] = 2 if random.random() < 0.9 else 4

def _g2_dead(grid):
    for r in range(4):
        for c in range(4):
            if grid[r][c] == 0:
                return False
            if c < 3 and grid[r][c] == grid[r][c + 1]:
                return False
            if r < 3 and grid[r][c] == grid[r + 1][c]:
                return False
    return True

def _g2_draw(grid, score):
    print(dim("2048 - arrows or W/A/S/D to move, q to quit"))
    print(f"Score: {score}")
    print("+" + "------+" * 4)
    for row in grid:
        cells = [f"{v:^6}" if v else "      " for v in row]
        print("|" + "|".join(cells) + "|")
        print("+" + "------+" * 4)

@game("2048", "2048 - slide tiles, merge numbers, reach 2048", ("g2048",))
def game_2048():
    print(bold(cyan("=== 2048 ===")) + dim(" - join tiles to reach 2048!"))
    grid = [[0] * 4 for _ in range(4)]
    _g2_add_tile(grid)
    _g2_add_tile(grid)
    score = 0
    won = False
    with RawKeys() as keys:
        _g2_draw(grid, score)
        while True:
            key = keys.read_key(blocking=True)
            if key in _QUIT or key in ("esc",):
                print(dim("Bye."))
                return
            d = _G2_DIRMAP.get(key)
            if not d:
                print(red("Use arrows or W/A/S/D."))
                continue
            moved, gain = _g2_move(grid, d)
            if not moved:
                continue
            score += gain
            _g2_add_tile(grid)
            _g2_draw(grid, score)
            if not won and any(v == 2048 for row in grid for v in row):
                won = True
                print(green(bold("2048! You win - keep playing or press q.")))
            if _g2_dead(grid):
                print(red(f"Game over - final score {score}."))
                return


@game("snake", "Snake - eat, grow, avoid walls and yourself", ())
def game_snake():
    W, H = 26, 14
    print(bold(cyan("=== Snake ===")) + dim(" - arrows/WASD steer, eat the *, dodge walls and yourself."))
    snake = deque([(W // 2, H // 2), (W // 2 - 1, H // 2)])
    d = (1, 0)
    score = 0
    DIRS = {"up": (0, -1), "down": (0, 1), "left": (-1, 0), "right": (1, 0),
            "w": (0, -1), "s": (0, 1), "a": (-1, 0), "d": (1, 0)}

    def spawn_food():
        free = [(x, y) for x in range(W) for y in range(H) if (x, y) not in snake]
        return random.choice(free) if free else None

    food = spawn_food()

    def render(first):
        rows = [f" Snake   score: {score}   (q quits)", "+" + "-" * W + "+"]
        for y in range(H):
            cells = []
            for x in range(W):
                if (x, y) == snake[0]:
                    cells.append("@")
                elif (x, y) in snake:
                    cells.append("o")
                elif (x, y) == food:
                    cells.append("*")
                else:
                    cells.append(" ")
            rows.append("|" + "".join(cells) + "|")
        rows.append("+" + "-" * W + "+")
        board = "\n".join(rows)
        if first:
            clear_screen()
            print(board)
        else:
            sys.stdout.write("\x1b[H" + board + "\n")
            sys.stdout.flush()

    def step():
        nonlocal d, score, food
        hx, hy = snake[0][0] + d[0], snake[0][1] + d[1]
        if hx < 0 or hx >= W or hy < 0 or hy >= H or (hx, hy) in snake:
            render(False)
            print(red(f" Game over! Final score: {score}"))
            return False
        snake.appendleft((hx, hy))
        if food is not None and (hx, hy) == food:
            score += 10
            food = spawn_food()
        else:
            snake.pop()
        return True

    with RawKeys() as keys:
        if keys.active:
            # Real-time mode with a true terminal.
            render(True)
            pending = None
            while True:
                t, tick = 0.0, 0.15
                while t < tick:
                    k = keys.read_key(blocking=False)
                    if k:
                        if k in _QUIT or k == "esc":
                            print(dim(" Bye."))
                            return
                        nd = DIRS.get(k)
                        if nd and (nd[0] != -d[0] or nd[1] != -d[1]):
                            pending = nd
                    time.sleep(0.02)
                    t += 0.02
                if pending:
                    d = pending
                    pending = None
                if not step():
                    return
                render(False)
        else:
            # Step mode for pipes/limited terminals: one direction per line.
            render(True)
            print(dim(" (Step mode: type one direction per line - w/a/s/d or up/down/left/right.)"))
            while True:
                k = keys.read_key(blocking=True)
                if k in _QUIT or k == "esc":
                    print(dim(" Bye."))
                    return
                nd = DIRS.get(k)
                if not nd:
                    continue
                if nd[0] == -d[0] and nd[1] == -d[1]:
                    continue
                d = nd
                if not step():
                    return
                render(False)


# ------------------------------------------------------------------
# Games: minesweeper
# ------------------------------------------------------------------
@game("mines", "Minesweeper - clear the 9x9 field, flag the 10 mines", ("minesweeper", "mine"))
def game_mines():
    print(bold(cyan("=== Minesweeper 9x9, 10 mines ==="))
          + dim(" - commands: r ROW COL (reveal), f ROW COL (flag), q (quit)"))
    SIZE, MINES = 9, 10
    mines, revealed, flags = set(), set(), set()
    started = False

    def neighbours(r, c):
        out = []
        for dr in (-1, 0, 1):
            for dc in (-1, 0, 1):
                if dr == dc == 0:
                    continue
                nr, nc = r + dr, c + dc
                if 0 <= nr < SIZE and 0 <= nc < SIZE:
                    out.append((nr, nc))
        return out

    def place_mines(sr, sc):
        banned = {(sr, sc)} | set(neighbours(sr, sc))
        pool = [(r, c) for r in range(SIZE) for c in range(SIZE) if (r, c) not in banned]
        mines.update(random.sample(pool, MINES))

    def render():
        print(dim(f"Flags used {len(flags)}/{MINES}"))
        print("   " + " ".join(str(c + 1) for c in range(SIZE)))
        for r in range(SIZE):
            row = []
            for c in range(SIZE):
                if (r, c) in revealed:
                    if (r, c) in mines:
                        row.append("*")
                    else:
                        n = sum(1 for p in neighbours(r, c) if p in mines)
                        row.append("." if n == 0 else str(n))
                elif (r, c) in flags:
                    row.append("F")
                else:
                    row.append("#")
            print(f"{r + 1:2d} " + " ".join(row))

    def reveal(r, c):
        stack = [(r, c)]
        while stack:
            p = stack.pop()
            if p in revealed or p in flags:
                continue
            revealed.add(p)
            if p in mines:
                return True
            if sum(1 for q in neighbours(*p) if q in mines) == 0:
                stack.extend(q for q in neighbours(*p) if q not in revealed)
        return False

    while True:
        render()
        if started and len(revealed) == SIZE * SIZE - MINES:
            print(green(bold("You cleared the field - win!")))
            return
        raw = ask("cmd (r/f ROW COL, q=quit): ").strip().lower()
        if raw in _QUIT:
            return
        parts = raw.split()
        if len(parts) != 3 or parts[0] not in ("r", "f"):
            print(red("Use: r ROW COL | f ROW COL | q"))
            continue
        try:
            r, c = int(parts[1]) - 1, int(parts[2]) - 1
        except ValueError:
            print(red("Rows and columns are numbers 1-9."))
            continue
        if not (0 <= r < SIZE and 0 <= c < SIZE):
            print(red("Out of range."))
            continue
        if parts[0] == "f":
            if (r, c) in revealed:
                print(yellow("Already revealed."))
                continue
            if (r, c) in flags:
                flags.discard((r, c))
            elif len(flags) < MINES:
                flags.add((r, c))
            else:
                print(red("All flags used - unflag one first."))
            continue
        if (r, c) in flags:
            print(yellow("That cell is flagged - unflag it first (f ROW COL)."))
            continue
        if (r, c) in revealed:
            print(yellow("Already open."))
            continue
        if not started:
            place_mines(r, c)
            started = True
        if reveal(r, c):
            render()
            print(red(bold("BOOM! You hit a mine.")))
            print(red("Mines were at: " + ", ".join(f"({r + 1},{c + 1})" for r, c in sorted(mines))))
            return
# -*- coding: utf-8 -*-
"""Part 2 of PyTerm: word banks and the remaining games."""

# ------------------------------------------------------------------
# Word banks
# ------------------------------------------------------------------
HANGMAN_WORDS = [
    ("python", "a programming language"), ("keyboard", "you type on it"),
    ("guitar", "six strings"), ("volcano", "it erupts"),
    ("pyramid", "ancient Egypt"), ("jungle", "dense forest"),
    ("galaxy", "billions of stars"), ("penguin", "the tuxedo bird"),
    ("kitten", "a baby cat"), ("library", "books live here"),
    ("compass", "it finds north"), ("lantern", "a portable light"),
    ("harvest", "the autumn gathering"), ("mountain", "Everest is one"),
    ("meteor", "a shooting star"), ("pirate", "sails and treasure"),
    ("rocket", "it goes to space"), ("sandwich", "a lunch classic"),
    ("scissors", "cuts paper"), ("telescope", "sees far away"),
    ("umbrella", "a rain shield"), ("whiskers", "cats have 24 of them"),
    ("zebra", "a striped horse"), ("anchor", "holds a ship"),
    ("balloon", "it floats up"), ("cactus", "a prickly desert plant"),
    ("dolphin", "a smart sea mammal"), ("engine", "it makes cars go"),
    ("forest", "lots of trees"), ("glacier", "a slow river of ice"),
    ("hammer", "nails' worst enemy"), ("island", "land surrounded by water"),
    ("jacket", "you wear it"), ("kangaroo", "hops with a pouch"),
    ("ladder", "you climb it"), ("magnet", "it attracts iron"),
    ("needle", "it sews thread"), ("orange", "a fruit and a color"),
    ("planet", "Earth is one"), ("quarter", "25 cents"),
    ("ribbon", "a gift decoration"), ("spider", "eight legs"),
    ("treasure", "X marks it"), ("wizard", "casts spells"),
    ("yogurt", "fermented milk"), ("amulet", "a lucky charm"),
]

HANGMAN_STAGES = [
    r"""
   +---+
   |   |
       |
       |
       |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
       |
       |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
   |   |
       |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
  /|   |
       |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
  /|\  |
       |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
  /|\  |
  /    |
       |
 =========""",
    r"""
   +---+
   |   |
   O   |
  /|\  |
  / \  |
       |
 =========""",
]

WORDLE_WORDS = [
    "apple", "brave", "bread", "brick", "chair", "chest", "clock", "cloud",
    "dance", "dream", "eagle", "earth", "fence", "flame", "grape", "green",
    "heart", "honey", "house", "juice", "lemon", "light", "money", "mouse",
    "music", "night", "ocean", "party", "pasta", "piano", "plant", "queen",
    "radio", "river", "salad", "sheep", "shirt", "smile", "space", "stone",
    "storm", "sugar", "table", "tiger", "train", "water", "whale", "wheel",
    "world", "zebra", "beach", "bloom", "candy", "comic", "coral", "crisp",
    "drive", "first", "ghost", "glass", "grade", "maple", "mango", "melon",
    "olive", "onion", "peach", "pearl", "phone", "pizza", "quilt", "robot",
    "shark", "snail", "spice", "spoon", "sunny", "thief", "toast", "tulip",
    "wheat", "hippo", "koala", "llama", "moose", "panda", "goose", "otter",
    "sloth", "rhino", "berry", "trick", "cabin", "camel", "civic", "cocoa",
    "dough", "flute", "globe", "vocal", "lunar", "mirth", "motor", "noble",
]

QUIZ = [
    ("What is the largest planet in our solar system?", ["Mars", "Jupiter", "Saturn", "Neptune"], 1),
    ("Which language is primarily used to style web pages?", ["HTML", "Python", "CSS", "SQL"], 2),
    ("How many continents are there?", ["5", "6", "7", "8"], 2),
    ("What does 'CPU' stand for?", ["Central Process Unit", "Central Processing Unit", "Computer Personal Unit", "Central Power Unit"], 1),
    ("Which planet is known as the Red Planet?", ["Venus", "Mars", "Mercury", "Jupiter"], 1),
    ("What is the chemical symbol for gold?", ["Ag", "Au", "Fe", "Go"], 1),
    ("Who wrote 'Romeo and Juliet'?", ["Dickens", "Shakespeare", "Chaucer", "Austen"], 1),
    ("Which data structure works First In, First Out?", ["Stack", "Queue", "Tree", "Heap"], 1),
    ("What is 2 to the power of 10?", ["512", "1024", "2048", "100"], 1),
    ("Which ocean is the largest?", ["Atlantic", "Indian", "Arctic", "Pacific"], 3),
    ("In what year did the first iPhone launch?", ["2005", "2006", "2007", "2008"], 2),
    ("Which animal is the fastest land animal?", ["Lion", "Cheetah", "Horse", "Greyhound"], 1),
    ("What does 'HTTP' stand for?", ["HyperText Transfer Protocol", "High Transfer Text Protocol", "Hyper Transfer Text Path", "HyperText Transport Port"], 0),
    ("Which country built the Great Wall?", ["Japan", "India", "China", "Mongolia"], 2),
    ("What is the smallest prime number?", ["0", "1", "2", "3"], 2),
    ("In Python, which keyword defines a function?", ["func", "def", "function", "lambda"], 1),
]

EMBEDDED_CATFACTS = [
    "Cats sleep 12 to 16 hours a day.",
    "A group of cats is called a clowder.",
    "Cats have about 230 bones.",
    "The ridged pattern on a cat's nose is unique, like a human fingerprint.",
    "Cats can rotate their ears 180 degrees.",
    "Cats cannot taste sweetness.",
    "Cats spend 30 to 50 percent of their waking hours grooming.",
    "A tail held straight up is a friendly greeting in cat language.",
    "Slow-blinking at a cat says 'I trust you' in cat language.",
    "Ginger cats are mostly male; calicos are almost always female.",
    "A cat's purr rumbles at 25 to 150 hertz.",
    "Adult cats mostly meow for humans, not for each other.",
    "Cats walk like camels and giraffes: both legs on one side move together.",
    "Cats can jump several times their own height.",
    "The oldest cat on record reportedly lived 38 years.",
    "Lilies are deadly to cats - keep the bouquet away.",
    "Never give cats paracetamol or ibuprofen.",
    "Cats sweat through their paw pads.",
    "A falling cat's righting reflex lets it twist to land on its feet.",
    "Cats have a third eyelid that helps protect their eyes.",
    "Kneading ('making biscuits') is a comfort behavior left over from kittenhood.",
    "Cats are crepuscular - most active at dawn and dusk.",
    "The tabby 'M' marking appears on the forehead of most tabby cats.",
    "A cat's whiskers are roughly as wide as its body, helping it judge gaps.",
    "Cats can hear frequencies up to about 64,000 hertz.",
    "A cat served as honorary mayor of a town in Alaska for about 20 years.",
    "The first organized cat show was held in London in 1871.",
    "Felicette, a stray from Paris, was the first cat in space (1963).",
    "Cats have five toes on each front paw and four on each back paw.",
    "No cat breed is truly hypoallergenic.",
]


# ------------------------------------------------------------------
# Games: board & card games
# ------------------------------------------------------------------
C4_W, C4_H = 7, 6

def _c4_drop(board, col, piece):
    for r in range(C4_H - 1, -1, -1):
        if board[r][col] == " ":
            board[r][col] = piece
            return r
    return -1

def _c4_win(board, piece):
    for r in range(C4_H):
        for c in range(C4_W):
            for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
                er, ec = r + 3 * dr, c + 3 * dc
                if 0 <= er < C4_H and 0 <= ec < C4_W:
                    if all(board[r + i * dr][c + i * dc] == piece for i in range(4)):
                        return True
    return False

def _c4_full(board):
    return all(board[0][c] != " " for c in range(C4_W))

def _c4_ai(board):
    free = [c for c in range(C4_W) if board[0][c] == " "]
    for c in free:
        b = [row[:] for row in board]
        _c4_drop(b, c, "O")
        if _c4_win(b, "O"):
            return c
    for c in free:
        b = [row[:] for row in board]
        _c4_drop(b, c, "X")
        if _c4_win(b, "X"):
            return c
    order = [3, 2, 4, 1, 5, 0, 6]
    safe = []
    for c in order:
        if c not in free:
            continue
        b = [row[:] for row in board]
        _c4_drop(b, c, "O")
        danger = False
        for cc in range(C4_W):
            if b[0][cc] == " ":
                b2 = [row[:] for row in b]
                _c4_drop(b2, cc, "X")
                if _c4_win(b2, "X"):
                    danger = True
                    break
        if not danger:
            safe.append(c)
    return safe[0] if safe else random.choice(free)

def _c4_render(board):
    print(" 1 2 3 4 5 6 7")
    print("+" + "-" * (2 * C4_W - 1) + "+")
    for r in range(C4_H):
        print("|" + "|".join(board[r]) + "|")
    print("+" + "-" * (2 * C4_W - 1) + "+")

@game("c4", "Connect Four - drop disks, line up four against the CPU", ("connect4", "connectfour"))
def game_c4():
    print(bold(cyan("=== Connect Four ===")) + dim(" - you are X, drop into columns 1-7, get four in a row."))
    board = [[" "] * C4_W for _ in range(C4_H)]
    _c4_render(board)
    while True:
        raw = ask("Your column (1-7, q=quit): ").strip().lower()
        if raw in _QUIT:
            return
        if not raw.isdigit() or not 1 <= int(raw) <= C4_W:
            print(red("Pick a column, 1-7."))
            continue
        if _c4_drop(board, int(raw) - 1, "X") < 0:
            print(yellow("Column full."))
            continue
        _c4_render(board)
        if _c4_win(board, "X"):
            print(green(bold("Four in a row - you win!")))
            return
        if _c4_full(board):
            print(yellow("Board full - it's a draw."))
            return
        col = _c4_ai(board)
        _c4_drop(board, col, "O")
        print(dim(f"CPU drops into column {col + 1}."))
        _c4_render(board)
        if _c4_win(board, "O"):
            print(red("CPU gets four in a row. You lose."))
            return
        if _c4_full(board):
            print(yellow("Board full - it's a draw."))
            return


# --- Blackjack ---
def _bj_deck():
    ranks = ["A", "2", "3", "4", "5", "6", "7", "8", "9", "10", "J", "Q", "K"]
    deck = [(r, s) for r in ranks for s in ("s", "h", "d", "c")]
    random.shuffle(deck)
    return deck

def _bj_card(c):
    return c[0] + c[1]

def _bj_hand(hand):
    return " ".join(_bj_card(c) for c in hand)

def _bj_val(hand):
    total, aces = 0, 0
    for r, _ in hand:
        if r == "A":
            total += 11
            aces += 1
        elif r in ("10", "J", "Q", "K"):
            total += 10
        else:
            total += int(r)
    while total > 21 and aces:
        total -= 10
        aces -= 1
    return total

@game("blackjack", "Blackjack - beat the dealer to 21 with chips on the line", ("bj", "21"))
def game_blackjack():
    print(bold(cyan("=== Blackjack ===")) + dim(" - h=hit, s=stand, d=double, q=quit."))
    chips = 100
    while True:
        if chips <= 0:
            print(red("Out of chips. Game over!"))
            return
        print(dim(f"Chips: {chips}"))
        raw = ask(f"Bet (1-{chips}, q=quit): ").strip().lower()
        if raw in _QUIT:
            return
        if not raw.isdigit() or not 1 <= int(raw) <= chips:
            print(red(f"Bet a whole number between 1 and {chips}."))
            continue
        bet = int(raw)
        deck = _bj_deck()
        player = [deck.pop(), deck.pop()]
        dealer = [deck.pop(), deck.pop()]
        pv, dv = _bj_val(player), _bj_val(dealer)
        if pv == 21 or dv == 21:
            print(f"You: {_bj_hand(player)} = {pv} | Dealer: {_bj_hand(dealer)} = {dv}")
            if pv == 21 and dv == 21:
                print(yellow("Double blackjack - push, bet returned."))
            elif pv == 21:
                chips += int(bet * 1.5)
                print(green(f"Blackjack! You win {int(bet * 1.5)} chips."))
            else:
                chips -= bet
                print(red("Dealer blackjack. You lose the bet."))
            continue
        busted = False
        while True:
            pv = _bj_val(player)
            print(f"You: {_bj_hand(player)} = {pv}   (dealer shows {_bj_card(dealer[0])})")
            if pv > 21:
                print(red(f"Bust with {pv}."))
                busted = True
                break
            if pv == 21:
                break
            mv = ask("(h)it / (s)tand / (d)ouble: ").strip().lower()
            if mv in _QUIT:
                return
            if mv == "h":
                player.append(deck.pop())
            elif mv == "s":
                break
            elif mv == "d" and len(player) == 2:
                if chips >= 2 * bet:
                    bet *= 2
                    print(dim(f"Doubled down to {bet} chips."))
                    player.append(deck.pop())
                else:
                    print(yellow("Not enough chips to double."))
            else:
                print(red("h, s or d (double only on your first two cards)."))
        if busted:
            chips -= bet
            continue
        dv = _bj_val(dealer)
        print(dim(f"Dealer reveals: {_bj_hand(dealer)} = {dv}"))
        while dv < 17:
            dealer.append(deck.pop())
            dv = _bj_val(dealer)
            print(dim(f"Dealer hits: {_bj_hand(dealer)} = {dv}"))
        pv = _bj_val(player)
        if dv > 21 or pv > dv:
            chips += bet
            print(green(f"You win {bet} chips!"))
        elif pv < dv:
            chips -= bet
            print(red("Dealer wins."))
        else:
            print(yellow("Push - bet returned."))


# --- Memory Match ---
def _mem_cell(s, size=4):
    parts = s.split()
    if len(parts) != 2:
        return None
    try:
        r, c = int(parts[0]), int(parts[1])
    except ValueError:
        return None
    r -= 1
    c -= 1
    if 0 <= r < size and 0 <= c < size:
        return (r, c)
    return None

@game("memory", "Memory Match - find all 8 hidden pairs in a 4x4 grid", ())
def game_memory():
    print(bold(cyan("=== Memory Match ===")) + dim(" - pick cards by row and column (e.g. 2 3)."))
    symbols = list("ABCDEFGH") * 2
    random.shuffle(symbols)
    grid = [symbols[i * 4:(i + 1) * 4] for i in range(4)]
    found = set()
    moves = 0

    def render(open_cells):
        print("   1 2 3 4")
        for r in range(4):
            row = []
            for c in range(4):
                if (r, c) in found or (r, c) in open_cells:
                    row.append(grid[r][c])
                else:
                    row.append("#")
            print(f"{r + 1}  " + " ".join(row))

    while len(found) < 16:
        render(set())
        print(dim(f"Moves: {moves}   Pairs found: {len(found) // 2}/8"))
        a = ask("First card (row col): ").strip().lower()
        if a in _QUIT:
            return
        p1 = _mem_cell(a)
        if p1 is None or p1 in found:
            print(red("Pick a hidden card like 2 3."))
            continue
        render({p1})
        b = ask("Second card: ").strip().lower()
        if b in _QUIT:
            return
        p2 = _mem_cell(b)
        if p2 is None or p2 == p1 or p2 in found:
            print(red("Pick a different hidden card."))
            continue
        moves += 1
        render({p1, p2})
        if grid[p1[0]][p1[1]] == grid[p2[0]][p2[1]]:
            found.add(p1)
            found.add(p2)
            print(green("A pair!"))
            time.sleep(0.8)
        else:
            print(yellow("No match - remember where they were."))
            ask("Press Enter to hide them again: ")
    print(green(bold(f"All 8 pairs found in {moves} moves!")))


# --- Simon ---
@game("simon", "Simon Says - repeat the growing color sequence", ())
def game_simon():
    print(bold(cyan("=== Simon Says ===")) + dim(" - watch the colors, then type them in order (e.g. rgby)."))
    seq = []
    while True:
        seq.append(random.choice("RGBY"))
        print(dim(f"Round {len(seq)} - watch the sequence..."))
        for ch in seq:
            print(bold("  " + ch))
            time.sleep(0.7)
        clear_screen()
        ans = ask(f"Round {len(seq)}: type the {len(seq)}-letter sequence: ").strip().lower()
        if ans in _QUIT:
            return
        if ans == "".join(seq).lower():
            print(green(f"Perfect! Sequence length so far: {len(seq)}"))
        else:
            print(red(f"Oops - it was {''.join(seq)}. You reached {len(seq) - 1} rounds."))
            return


# --- Battleship ---
SHIPS = [("Carrier", 5), ("Battleship", 4), ("Cruiser", 3), ("Submarine", 3), ("Destroyer", 2)]
_SHIPS_RE1 = re.compile(r"^([a-j])(10|[1-9])$")
_SHIPS_RE2 = re.compile(r"^(10|[1-9])([a-j])$")

def _ship_place():
    occupied = set()
    fleet = []
    for name, size in SHIPS:
        while True:
            horiz = random.random() < 0.5
            if horiz:
                r0 = random.randrange(10)
                c0 = random.randrange(10 - size + 1)
            else:
                r0 = random.randrange(10 - size + 1)
                c0 = random.randrange(10)
            cells = [(r0 + (0 if horiz else i), c0 + (i if horiz else 0)) for i in range(size)]
            if not any(p in occupied for p in cells):
                occupied.update(cells)
                fleet.append((name, cells))
                break
    return fleet

def _ships_parse(s):
    m = _SHIPS_RE1.match(s) or _SHIPS_RE2.match(s)
    if not m:
        return None
    g = m.groups()
    if g[0].isalpha():
        col, row = "abcdefghij".index(g[0]), int(g[1]) - 1
    else:
        row, col = int(g[0]) - 1, "abcdefghij".index(g[1])
    return row, col

def _ships_name(p):
    return f"{'ABCDEFGHIJ'[p[1]]}{p[0] + 1}"

def _ships_neighbours(p):
    r, c = p
    out = []
    for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
        nr, nc = r + dr, c + dc
        if 0 <= nr < 10 and 0 <= nc < 10:
            out.append((nr, nc))
    return out

def _ships_enemy_board(hits, misses):
    lines = ["    " + " ".join("ABCDEFGHIJ")]
    for r in range(10):
        row = []
        for c in range(10):
            p = (r, c)
            if p in hits:
                row.append("X")
            elif p in misses:
                row.append("o")
            else:
                row.append(".")
        lines.append(f"{r + 1:2d} " + " ".join(row))
    return "\n".join(lines)

def _ships_own_board(fleet, hits, misses):
    ship_cells = {p: True for _, cs in fleet for p in cs}
    lines = ["    " + " ".join("ABCDEFGHIJ")]
    for r in range(10):
        row = []
        for c in range(10):
            p = (r, c)
            if p in hits:
                row.append("X")
            elif p in misses:
                row.append("o")
            elif p in ship_cells:
                row.append("S")
            else:
                row.append(".")
        lines.append(f"{r + 1:2d} " + " ".join(row))
    return "\n".join(lines)

@game("ships", "Battleship - sink the Opponent's fleet before they sink yours", ("battleship", "bs"))
def game_ships():
    print(bold(cyan("=== Battleship ===")) + dim(" - fire at cells like B4. Columns A-J, rows 1-10."))
    ai_fleet = _ship_place()
    my_fleet = _ship_place()
    ai_cells = {p for _, cs in ai_fleet for p in cs}
    my_cells = {p for _, cs in my_fleet for p in cs}
    hits_ai, misses_ai = set(), set()
    hits_me, misses_me = set(), set()
    sunk_ai, sunk_me = set(), set()
    ai_targets = []

    def ai_pick():
        while ai_targets:
            q = ai_targets.pop(0)
            if q not in hits_me and q not in misses_me:
                return q
        while True:
            q = (random.randrange(10), random.randrange(10))
            if q not in hits_me and q not in misses_me:
                return q

    while True:
        print(cyan("Enemy waters:"))
        print(_ships_enemy_board(hits_ai, misses_ai))
        print(cyan("Your fleet:"))
        print(_ships_own_board(my_fleet, hits_me, misses_me))
        raw = ask("Fire at (e.g. B4, q=quit): ").strip().lower()
        if raw in _QUIT:
            return
        tgt = _ships_parse(raw)
        if tgt is None:
            print(red("Use a cell like B4 (columns A-J, rows 1-10)."))
            continue
        p = tgt
        if p in hits_ai or p in misses_ai:
            print(yellow("You already fired there."))
            continue
        if p in ai_cells:
            hits_ai.add(p)
            print(green("HIT!"))
            for name, cells in ai_fleet:
                if p in cells and name not in sunk_ai and all(q in hits_ai for q in cells):
                    sunk_ai.add(name)
                    print(green(bold(f"You sank their {name}!")))
        else:
            misses_ai.add(p)
            print("Miss.")
        if len(sunk_ai) == len(ai_fleet):
            print(green(bold("You destroyed the enemy fleet - victory!")))
            return
        p = ai_pick()
        if p in my_cells:
            hits_me.add(p)
            print(red(f"CPU fires at {_ships_name(p)} - HIT!"))
            for name, cells in my_fleet:
                if p in cells and name not in sunk_me and all(q in hits_me for q in cells):
                    sunk_me.add(name)
                    print(red(bold(f"CPU sank your {name}!")))
            for q in _ships_neighbours(p):
                if q not in hits_me and q not in misses_me:
                    ai_targets.append(q)
        else:
            misses_me.add(p)
            print(dim(f"Opponent fires at {_ships_name(p)} - miss."))
        if len(sunk_me) == len(my_fleet):
            print(red(bold("Your fleet is destroyed. Opponent wins.")))
            return


# --- Quiz ---
@game("quiz", "Quiz - 16 multiple-choice questions, mixed topics", ("trivia",))
def game_quiz():
    print(bold(cyan("=== Quiz ===")) + dim(" - answer with a, b, c or d. q quits."))
    qs = list(QUIZ)
    random.shuffle(qs)
    score = 0
    asked = 0
    for q, opts, ans in qs:
        asked += 1
        print(cyan(f"Q{asked}. {q}"))
        for i, o in enumerate(opts):
            print(f"   {'abcd'[i]}) {o}")
        raw = ask("Your answer: ").strip().lower()
        if raw in _QUIT:
            break
        if raw in ("a", "b", "c", "d"):
            if "abcd".index(raw) == ans:
                score += 1
                print(green("Correct!"))
            else:
                print(red(f"Nope - it was {'abcd'[ans]}) {opts[ans]}"))
        else:
            print(red("Answer with a, b, c or d."))
    print(bold(f"Score: {score}/{asked}"))


# --- Pig (dice) ---
@game("pig", "Pig - a dice race to 100 against the Opponent", ("dice",))
def game_pig():
    print(bold(cyan("=== Pig ===")) + dim(" - race to 100 points. r=roll, h=hold. Roll a 1 and lose your turn points."))
    you = cpu = 0
    while True:
        turn = 0
        while True:
            raw = ask(f"[you {you} | Opponent {cpu}] turn points {turn} - (r)oll or (h)old: ").strip().lower()
            if raw in _QUIT:
                return
            if raw == "h":
                break
            if raw != "r":
                print(red("Answer r or h."))
                continue
            die = random.randint(1, 6)
            print(f"You rolled: {die}")
            if die == 1:
                turn = 0
                print(red("Pigged out! Turn lost."))
                break
            turn += die
            if you + turn >= 100:
                break
        you += turn
        print(green(f"You bank {turn} points. You: {you}"))
        if you >= 100:
            print(green(bold("You win!")))
            return
        turn = 0
        while cpu + turn < 100:
            die = random.randint(1, 6)
            if die == 1:
                turn = 0
                print("Opponent rolls: 1 - pigged out!")
                break
            turn += die
            print(f"Opponent rolls: {die} (turn total {turn})")
            if turn >= 20:
                break
        cpu += turn
        print(f"The Opponent banks {turn} points. CPU: {cpu}")
        if cpu >= 100:
            print(red("The Opponent reached 100 first. You lose."))
            return


# --- Higher or Lower ---
def _hl_name(v):
    return {11: "J", 12: "Q", 13: "K", 14: "A"}.get(v, str(v))

@game("hl", "Higher or Lower - guess the next card, build a streak", ("higherlower", "higher"))
def game_hl():
    print(bold(cyan("=== Higher or Lower ===")) + dim(" - will the next card be higher or lower? (2-10, J, Q, K, A)"))
    while True:
        card = random.randint(2, 14)
        streak = 0
        while True:
            print(f"Card: {_hl_name(card)}")
            raw = ask("(h)igher / (l)ower / q: ").strip().lower()
            if raw in _QUIT:
                return
            if raw not in ("h", "l"):
                print(red("Answer h or l."))
                continue
            nxt = random.randint(2, 14)
            print(f"Next card: {_hl_name(nxt)}")
            if nxt == card:
                print(yellow("Push - same value. Go again."))
                card = nxt
                continue
            good = (nxt > card) if raw == "h" else (nxt < card)
            card = nxt
            if good:
                streak += 1
                print(green(f"Nice! Streak: {streak}"))
            else:
                print(red(f"Wrong! Streak ended at {streak}."))
                break
        if ask("Play again? [y/n]: ").strip().lower() in ("n", "no"):
            return
# -*- coding: utf-8 -*-
"""Part 3 of PyTerm: shell commands and the main loop."""

# ------------------------------------------------------------------
# Alias map (game name / alias -> game entry)
# ------------------------------------------------------------------
ALIASES = {}
for _g in GAMES.values():
    for _a in _g["aliases"]:
        ALIASES[_a] = _g


# ------------------------------------------------------------------
# Cat facts
# ------------------------------------------------------------------
CATFACTS_FILE_CANDIDATES = [
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "catfacts.txt"),
    os.path.join(os.getcwd(), "catfacts.txt"),
]

EMBEDDED = EMBEDDED_CATFACTS

def _load_catfacts():
    for path in CATFACTS_FILE_CANDIDATES:
        try:
            with open(path, "r", encoding="utf-8") as fh:
                facts = [ln.strip() for ln in fh if ln.strip()]
            if facts:
                return facts, path
        except OSError:
            continue
    return EMBEDDED, None

def cmd_catfacts(args):
    facts, src = _load_catfacts()
    n = 1
    if args:
        a = args[0].lower()
        if a == "all":
            n = len(facts)
        else:
            try:
                n = int(a)
            except ValueError:
                print(red("Usage: catfacts [count] (e.g. catfacts 3, catfacts all)"))
                return
    n = max(0, n)
    k = min(n, len(facts))
    if k == 0:
        return
    idxs = random.sample(range(len(facts)), k)
    for j, i in enumerate(idxs, 1):
        prefix = "" if k == 1 else dim(f"{j}. ")
        print(prefix + facts[i])
    if src is None:
        print(dim("(Mini built-in list - keep catfacts.txt next to pyterm.py for the full 1000.)"))
    else:
        print(dim(f"[fact(s) from a list of {len(facts)} in {os.path.basename(src)}]"))


# ------------------------------------------------------------------
# run / google
# ------------------------------------------------------------------
def cmd_run(args):
    if not args:
        print(red("Usage: run <powershell command>   e.g. run Get-Process | Select -First 5"))
        return
    cmdline = " ".join(args)
    print(dim(f"$ {cmdline}"))
    if IS_WINDOWS:
        exe = shutil.which("powershell") or shutil.which("pwsh") or "powershell"
        subprocess.run([exe, "-NoProfile", "-Command", cmdline])
        return
    exe = shutil.which("pwsh") or shutil.which("powershell") or shutil.which("powershell.exe")
    if exe:
        subprocess.run([exe, "-NoProfile", "-Command", cmdline])
    else:
        print(dim("PowerShell not found on this machine - running with the system shell instead."))
        subprocess.run(cmdline, shell=True)

def cmd_google(args):
    query = " ".join(args).strip()
    if not query:
        query = ask("Search Google for: ").strip()
        if not query:
            print(red("Nothing to search."))
            return
    url = "https://www.google.com/search?q=" + urllib.parse.quote_plus(query)
    opened = webbrowser.open(url)
    if opened:
        print(green(f"Opening Google results for '{query}' in your browser..."))
    else:
        print(red("Couldn't launch a browser from here, Either you have no internet connection or your internet is bad visit the url at:"))
        print(blue(url))


# ------------------------------------------------------------------
# Shell utilities
# ------------------------------------------------------------------
def cmd_ls(args):
    try:
        if IS_WINDOWS:
            subprocess.run(["cmd", "/c", "dir"] + list(args))
        else:
            subprocess.run(["ls", "-F"] + list(args))
    except OSError as e:
        print(red(f"ls failed: {e}"))

def cmd_cd(args):
    target = " ".join(args).strip() or os.path.expanduser("~")
    target = os.path.expanduser(target)
    try:
        os.chdir(target)
    except OSError as e:
        print(red(f"cd: {e}"))

def cmd_pwd(args):
    print(os.getcwd())

def cmd_echo(args):
    print(" ".join(args))

def cmd_date(args):
    print(datetime.datetime.now().strftime("%Y-%m-%d %H:%M:%S"))

def cmd_whoami(args):
    try:
        print(getpass.getuser())
    except Exception:
        print(os.environ.get("USER") or os.environ.get("USERNAME") or "unknown")

def cmd_history(args):
    h = STATE["history"]
    for i, line in enumerate(h[-30:], start=max(1, len(h) - 29)):
        print(dim(f"{i:>4}  ") + line)

def cmd_clear(args):
    clear_screen()

def cmd_games(args):
    print(bold("Built-in games:"))
    for key, g in GAMES.items():
        aliases = ", ".join(a for a in g["aliases"] if a != key)
        extra = dim(f"   (aka: {aliases})") if aliases else ""
        print(f"  {cyan(key.ljust(10))} {g['desc']}{extra}")

def cmd_play(args):
    if not args:
        cmd_games([])
        return
    key = args[0].lower()
    entry = ALIASES.get(key)
    if not entry:
        print(red(f"Unknown game '{key}'. Type 'games' for the list."))
        return
    run_game(entry["fn"])

def cmd_about(args):
    import platform
    facts, src = _load_catfacts()
    print(bold(f"PyTerm Games v{VERSION}"))
    print(f"  Python {platform.python_version()} on {platform.system()} {platform.release()}")
    print(f"  {len(GAMES)} games built in")
    src_note = f" from {os.path.basename(src)}" if src else " (mini built-in list)"
    print(f"  Cat facts loaded: {len(facts)}{src_note}")
    print(dim("  Type 'help' for commands and 'games' to play."))

HELP_TEXT = """Commands:
  help                     show this help
  games                    list the built-in games
  play <game>              start a game (just typing its name works too)
  run <command>            run a PowerShell command (falls back to sh on Linux/macOS)
  google <query>           search Google in your default browser
  catfacts [count]         print random cat facts from a list of 1000
  ls / dir                 list files in the current folder
  cd <folder>              change folder (cd with no argument goes home)
  pwd                      show the current folder
  echo <text>              print text
  date / time              show date and time
  whoami                   show your username
  history                  show recent commands
  clear / cls              clear the screen
  about                    about this terminal
  exit / quit              leave PyTerm

Games (type the name directly, e.g. `snake`, or use `play <game>`):
  guess    Rock-paper-scissors   ttt        hangman   wordle    2048
  snake    mines     c4         blackjack memory    simon
  ships    quiz      pig        hl

Tip: Ctrl+C interrupts the current game and returns to the normal powershell terminal."""

def cmd_help(args):
    print(HELP_TEXT)


COMMANDS = {
    "help": cmd_help,
    "games": cmd_games,
    "play": cmd_play,
    "run": cmd_run,
    "google": cmd_google,
    "search": cmd_google,
    "catfacts": cmd_catfacts,
    "catfact": cmd_catfacts,
    "cats": cmd_catfacts,
    "facts": cmd_catfacts,
    "ls": cmd_ls,
    "dir": cmd_ls,
    "cd": cmd_cd,
    "pwd": cmd_pwd,
    "echo": cmd_echo,
    "date": cmd_date,
    "time": cmd_date,
    "whoami": cmd_whoami,
    "history": cmd_history,
    "clear": cmd_clear,
    "cls": cmd_clear,
    "about": cmd_about,
}


# ------------------------------------------------------------------
# Main loop
# ------------------------------------------------------------------
def _prompt():
    cwd = os.getcwd()
    home = os.path.expanduser("~")
    if cwd.startswith(home):
        cwd = "~" + cwd[len(home):]
    return C("PyTerm", "96") + C(" " + cwd, "90") + C(" > ", "92")

def main():
    if not IS_WINDOWS:
        try:
            import readline  # noqa: F401 - enables arrow keys in input() on Unix
        except ImportError:
            pass
    facts, src = _load_catfacts()
    print(cyan(BANNER))
    print(dim(f"  Welcome! {len(GAMES)} games loaded, {len(facts)} cat facts ready."
              + ("" if src else " (catfacts.txt not found next to pyterm.py - using mini list)")))
    print(dim("  Type 'help' for commands, 'games' to see the games, and 'exit' to quit the terminal and go back to the home page."))
    while True:
        try:
            line = input(_prompt())
        except KeyboardInterrupt:
            print()
            continue
        except EOFError:
            print(dim("Bye!"))
            return
        stripped = line.strip()
        if not stripped:
            continue
        STATE["history"].append(stripped)
        try:
            parts = shlex.split(stripped, posix=(not IS_WINDOWS))
        except ValueError:
            parts = stripped.split()
        if not parts:
            continue
        cmd, args = parts[0].lower(), parts[1:]
        if cmd in ("exit", "quit", "bye", ":q"):
            print(dim("Bye!"))
            return
        fn = COMMANDS.get(cmd)
        try:
            if fn:
                fn(args)
            elif cmd in ALIASES:
                run_game(ALIASES[cmd]["fn"])
            else:
                near = difflib.get_close_matches(cmd, list(COMMANDS) + list(ALIASES), n=1)
                msg = f"Unknown command: {cmd}. Type 'help'."
                if near:
                    msg += f" Did you mean '{near[0]}'?"
                print(red(msg))
        except KeyboardInterrupt:
            print(red(" ^C"))
        except QuitGame:
            print(dim("[back to the shell]"))
        except Exception as e:  # keep the shell alive no matter what
            print(red(f"Error: {e.__class__.__name__}: {e}"))

if __name__ == "__main__":
    main()
