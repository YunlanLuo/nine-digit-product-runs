"""Recheck all three witnesses using only Python integers and decimal digits."""
from fractions import Fraction
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "witnesses"
CASES = [
    ("nine757.txt", 9, 757, 542, (1001, 263, 56, 89), Fraction(0)),
    ("eight278.txt", 8, 278, 199, (94, 99, 67, 90), Fraction(12706092, 125)),
    ("eight474.txt", 8, 474, 337, (537, 184, 36, 73), Fraction(0)),
]


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def digit_product(n):
    return prod(int(c) for c in str(n))


def verify(filename, length, start_width, step_width, exponents, next_ratio):
    a, b = (ROOT / filename).read_text(encoding="ascii").splitlines()
    n, p = int(a), int(b)
    require(a == str(n) and b == str(p) and min(n, p) > 0, filename)
    require((len(a), len(b)) == (start_width, step_width), filename)
    require(p == prod(t**e for t, e in zip((2, 3, 5, 7), exponents)), filename)
    x = n
    for i in range(length):
        require(x == n + i * p, (filename, i, "iteration"))
        y = digit_product(x)
        require(y == p, (filename, i, "product"))
        x += y
    require(x == n + length * p, (filename, "next input"))
    y = digit_product(x)
    require(y != p and Fraction(y, p) == next_ratio, (filename, "next ratio"))
    print(f"{filename}  {length} equal products  next product / step = {next_ratio}")


if __name__ == "__main__":
    for case in CASES:
        verify(*case)
