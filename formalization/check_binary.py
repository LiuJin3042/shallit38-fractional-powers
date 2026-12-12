"""Independent finite checks. Does not parse Lean or use its decoder."""
from itertools import product


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def encode(B, w):
    return ''.join(B[int(x)] for x in w)


def local(B, c, L, cut):
    m = len(B[0])
    require(len(B[1]) == m, B)
    require(B[0][0] != B[1][0] and B[0][-1] != B[1][-1], B)
    seen = {}
    starts = pairs = 0
    for u in map(''.join, product('01', repeat=4)):
        if '000' in u or '111' in u:
            continue
        y = encode(B, u)
        for r in range(m):
            starts += 1
            key = y[r:r+L]
            require(len(key) == L and seen.setdefault(key, r) == r, (u, r))
            for p in range(1, cut):
                if p % m == 0:
                    continue
                t = c*p//3 + 1
                require(r+p+t <= len(y) and y[r:r+t] != y[r+p:r+p+t], (u, r, p))
                pairs += 1
    print(B, "starts", starts, "keys", len(seen), "short comparisons", pairs)


def seed(w):
    n = len(w)
    y = w*3
    for p in range(1, n):
        for r in range(n):
            require(y[r:r+p+1] != y[r+p:r+2*p+1], (w, r, p))
    print(w, "C3 OK")


mu = ('01', '10')
sigma = ('01', '100100110110')
H = tuple(encode(sigma, w) for w in mu)
local(mu, 3, 4, 3)
local(H, 5, 27, 16)
for w in ('01', '10', '010', '001', '00101101'):
    seed(w)

