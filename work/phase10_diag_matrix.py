"""Mikrodiagnose: ist die implementierte Crank-Nicolson-Matrix gewichtet unitar?

Es wird fur ein kleines Gitter die volle Matrix H der Diskretisierung
A(n) phi_nn + V(n) phi (mit Rand lap = -2 phi_i/h^2) dicht aufgebaut, daraus
M = (I - i dt H/2)^{-1} (I + i dt H/2) gebildet und M^dagger D M mit
D = diag(mu_i) verglichen. Zusaendlich wird der Residual des tridiagonalen
Thomas-Losers gegen die dichte Loesung gerechnet.
"""
import cmath
import math

HB = 1.0
BE = 1.0
M0 = 0.8
B00 = -9.0 / 8.0


def A_f(x):
    return HB ** 2 * BE / 2 * math.exp(-3 * x)


def V_f(x):
    return A_f(x) * B00 + HB * M0 / 2


def mu_f(x):
    return math.exp(3 * x) / BE


N = 6
h = 0.25
grid = [-1.0 + h * (i + 1) for i in range(N)]
dt = 0.05

# dichte Matrix H
Hm = [[0j] * N for _ in range(N)]
for i in range(N):
    Hm[i][i] = -2 * A_f(grid[i]) / h ** 2 + V_f(grid[i])
    if 0 < i < N - 1:
        Hm[i][i - 1] = A_f(grid[i]) / h ** 2
        Hm[i][i + 1] = A_f(grid[i]) / h ** 2
    else:
        # Rand: lap = -2 phi_i / h^2, also kein Nachbaranteil? - konsistent mit Code:
        # Der Code setzt lap = -2 phi_i/h^2, d. h. die Nachbarn werden ignoriert.
        pass

print("Gitter:", ["%.4f" % x for x in grid])

# 1) gewichtete Symmetrie von H
worst = 0.0
for i in range(N):
    for j in range(N):
        worst = max(worst, abs(mu_f(grid[i]) * Hm[i][j] - mu_f(grid[j]) * Hm[j][i]))
print("max Defekt mu_i H_ij - mu_j H_ji = %.3e" % worst)

# 2) CN-Matrix dicht: M = L^{-1} R mit L = I - i dt H/2, R = I + i dt H/2
I = [[1 if i == j else 0 for j in range(N)] for i in range(N)]
L = [[I[i][j] - 0.5j * dt * Hm[i][j] for j in range(N)] for i in range(N)]
R = [[I[i][j] + 0.5j * dt * Hm[i][j] for j in range(N)] for i in range(N)]


def invert(mat):
    n = len(mat)
    a = [[complex(mat[i][j]) for j in range(n)] + [1 if i == k else 0 for k in range(n)]
         for i in range(n)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(a[r][c]))
        a[c], a[p] = a[p], a[c]
        piv = a[c][c]
        for j in range(2 * n):
            a[c][j] /= piv
        for r in range(n):
            if r != c and a[r][c] != 0:
                f = a[r][c]
                for j in range(2 * n):
                    a[r][j] -= f * a[c][j]
    return [[a[i][n + j] for j in range(n)] for i in range(n)]


Lin = invert(L)
Mm = [[sum(Lin[i][k] * R[k][j] for k in range(N)) for j in range(N)] for i in range(N)]

worst_u = 0.0
skala = 0.0
for i in range(N):
    for j in range(N):
        val = sum(Mm[k][i].conjugate() * mu_f(grid[k]) * Mm[k][j] for k in range(N))
        soll = mu_f(grid[i]) if i == j else 0.0
        worst_u = max(worst_u, abs(val - soll))
        skala = max(skala, abs(val))
print("max Defekt M^dag D M - D = %.3e (Skala %.3e)" % (worst_u, skala))

# 3) derselbe Schritt mit Thomas, dann Residual gegen dichte Multiplikation
def thomas(lo, d, up, b):
    n = len(d)
    dd = list(d)
    bb = list(b)
    for i in range(1, n):
        m = lo[i] / dd[i - 1]
        dd[i] -= m * up[i - 1]
        bb[i] -= m * bb[i - 1]
    y = [0j] * n
    y[n - 1] = bb[n - 1] / dd[n - 1]
    for i in range(n - 2, -1, -1):
        y[i] = (bb[i] - up[i] * y[i + 1]) / dd[i]
    return y


psi = [complex(math.cos(1.3 * x), math.sin(1.3 * x)) for x in grid]
re = []
for i in range(N):
    lap = (psi[i - 1] - 2 * psi[i] + psi[i + 1]) / h ** 2 if 0 < i < N - 1 else (-2 * psi[i]) / h ** 2
    re.append(psi[i] + 0.5j * dt * (A_f(grid[i]) * lap + V_f(grid[i]) * psi[i]))
d = [1.0 - 0.5j * dt * (-2 * A_f(x) / h ** 2 + V_f(x)) for x in grid]
lo = [0j] + [-0.5j * dt * A_f(grid[i]) / h ** 2 for i in range(1, N)]
up = [-0.5j * dt * A_f(grid[i]) / h ** 2 for i in range(N - 1)] + [0j]
y = thomas(lo, d, up, re)

# y direkt mit Mm vergleichen
yd = [sum(Mm[i][k] * psi[k] for k in range(N)) for i in range(N)]
print("max |Thomas - dichte CN-Matrix| = %.3e (Skala %.3e)"
      % (max(abs(a - b) for a, b in zip(y, yd)), max(abs(z) for z in yd)))
res = [sum(L[i][k] * y[k] for k in range(N)) - re[i] for i in range(N)]
print("max Residual L y - rhs = %.3e" % max(abs(z) for z in res))


def gnorm(v):
    return sum(mu_f(x) * abs(z) ** 2 for x, z in zip(grid, v))


print("Norm: vorher %.10e, nach Thomas %.10e, nach dicht %.10e"
      % (gnorm(psi), gnorm(y), gnorm(yd)))

# 4) Eigenwerte von H (D-symmetrisierbar -> reell?), ueber die similarity-Transformierte
S = [[math.sqrt(mu_f(grid[i])) * Hm[i][j] / math.sqrt(mu_f(grid[j])) for j in range(N)]
     for i in range(N)]
worst_s = max(abs(S[i][j] - S[j][i].conjugate()) for i in range(N) for j in range(N))
print("max Defekt der symmetrisierten Matrix (S_ij - conj S_ji) = %.3e" % worst_s)

# 5) wie gross sind dt*|H| und die Bedingungszahlen?
za = max(abs(Hm[i][j]) for i in range(N) for j in range(N))
print("max |H_ij| = %.3e, dt*max|H_ij| = %.3e" % (za, dt * za))
print("A/h^2: links %.3e rechts %.3e" % (A_f(grid[0]) / h ** 2, A_f(grid[-1]) / h ** 2))
