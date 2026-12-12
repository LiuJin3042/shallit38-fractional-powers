"""Independent reproduction of the finite lemmas in Complete.lean (Python 3).
This script is optional. The Lean file does not read its output.
"""
from fractions import Fraction
from itertools import product

L = ("0121021201210", "1202102012021", "2010210120102")
F = L[:2] + ("2010210120212012102120210120102",)
seeds = ("02", "012", "0102", "010212", "01021012", "010201210212",
         "010201202101210212")


def encode(f, word):
    return "".join(f[int(x)] for x in word)


def require(test, detail):
    if not test:
        raise ValueError(detail)


def local(f):
    # At each starting position record the letter and the offset in its image.
    decoder = {}
    starts = 0
    for a, b, c in product(range(3), repeat=3):
        if a == b or b == c:
            continue
        image = f[a] + f[b] + f[c]
        for r in range(len(f[a])):
            v = image[r:]
            require(len(v) >= 20, (image, r))
            require(decoder.setdefault(v[:11], (a, r)) == (a, r), (v, a, r))
            for p in range(1, 11):
                require(v[:p] != v[p:2*p], (v, p))
            starts += 1
    return starts, len(decoder)


def longest_match(word, p):
    best = run = 0
    for a, b in zip(word, word[p:]):
        run = run + 1 if a == b else 0
        best = max(best, run)
    return best


def exponent(word):
    return max(Fraction(p + longest_match(word, p), p) for p in range(1, len(word)))


def main():
    for f in (L, F):
        require(all(s[0] == str(i) for i, s in enumerate(f)), f)
        print("Block lengths, starting positions and distinct keys",
              list(map(len, f)), local(f))
    costs = [len(encode(F, w)) for w in L]
    require(max(costs) <= 260, costs)
    print("Lengths of F(L(a))", costs)
    for u in seeds:
        require(u.endswith("2"), u)
        worst = max(Fraction(longest_match(u+u, d), d)
                    for d in range(1, 2*len(u)) if d != len(u))
        require(worst <= Fraction(10, 11), u)
        print("Seed", u, "maximal off-period match ratio", worst)
    # Finite witnesses in Ferudun, Proposition 6.1, through N = 32.
    words = ("0", "010", "02101", "1020120", "10121020120",
             "102012101202101", "10201202102012101202101",
             "1020121012021020120210121020120")
    end = Fraction(4, 3)
    for w in words:
        n = len(w) + 1
        f = {2: ("0", "1", "12"), 4: ("0", "1", "212")}.get(n, ("0", "12", "102"))
        x = w+"2"+w
        y = encode(f, x)
        lo, hi = exponent(y), exponent(x)
        require(lo <= end < hi and hi == 2-Fraction(1, n), (n, lo, hi))
        end = hi
        print(f"N = {n:2d}   image = {lo}   source = {hi}")
    require(end >= 2-Fraction(1, 27), end)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()

