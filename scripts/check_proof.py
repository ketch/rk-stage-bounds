"""Independent check of writeup/proof/proof.tex (Thm A Steps 1-5, Prop weights, Appendix A).

Written by the manager without using cgpt/check-proof-resultants.py. Exact sympy arithmetic, nu symbolic.
Part 1: small identities (quick). Part 2: the geometric-family eliminations (R1)-(R3) of Appendix A.
Names here vs the paper: Tdet = Theta, Om = Omega, Cc = C_i, L = L_i, B = B_i, Dj = Delta_j (times U_j^3);
the paper's n is nu here and c8 is z.
"""
import sys, time
import sympy as sp

t, x, y, nu, c8 = sp.symbols("t x y nu c8")
T0 = time.time()


def M(i, a=nu):
    """int_0^1 t^i (1-t)^a dt."""
    return sp.factorial(i) / sp.rf(a + 1, i + 1)


def bracket(F, a=nu):
    """int_0^1 (1-t)^a F(t) dt for a polynomial F in t (coefficients may involve x, y, nu)."""
    P = sp.Poly(sp.expand(F), t)
    return sp.together(sum(coef * M(k[0], a) for k, coef in P.terms()))


def J(F):
    return sp.integrate(F, (t, 0, t))


def ok(name, cond):
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    if not cond:
        ok.failed += 1
ok.failed = 0

f = 17*nu**3 - 56*nu**2 - 619*nu - 942
g = 17*nu**3 - 5*nu**2 - 680*nu - 1600
e = 1019*nu**3 + 1387*nu**2 - 13031*nu - 25663
P10 = (181897*nu**10 + 3754408*nu**9 + 89596044*nu**8 + 1275659528*nu**7 + 13565439206*nu**6
       + 110529346632*nu**5 + 610179068588*nu**4 + 2120860570232*nu**3 + 4421968363929*nu**2
       + 5053769416720*nu + 2436961000000)

# ---------------- Part 1 ----------------
m = sp.Symbol("m")
# Lemma calc (iv)/(v) spot checks on monomials, with L_n(f) = int (1-t)^n/n! f
n_ = sp.Symbol("n")
def L(F, n=n_):
    return sp.simplify(bracket(F, n) / sp.factorial(n))
for k in range(4):
    for jj in range(3):
        fk = t**k
        Jj = fk
        for _ in range(jj):
            Jj = J(Jj)
        lhs = Jj
        for _ in range(1):
            pass
        tf = t*fk
        Jtf = tf
        for _ in range(jj):
            Jtf = J(Jtf)
        ok(f"calc(v) k={k} j={jj}", sp.simplify(L(Jtf) - (L(Jj) - (n_+jj+1)*L(J(Jj)))) == 0)
# P_nu is orthogonal cubic for t(1-t)^nu
Pnu = (nu+5)*(nu+6)*(nu+7)*t**3 - 12*(nu+5)*(nu+6)*t**2 + 36*(nu+5)*t - 24
ok("P_nu orthogonal to 1,t,t^2 for t(1-t)^nu",
   all(sp.simplify(bracket(t*t**i*Pnu)) == 0 for i in range(3)))
# eq:quad: monic orthogonal quadratic of t(1-t)^(m+3)
pi_q = t**2 - 6/(m+8)*t + 6/((m+7)*(m+8))
ok("eq:quad orthogonal to 1,t for t(1-t)^(m+3)",
   all(sp.simplify(bracket(t*t**i*pi_q, m+3)) == 0 for i in range(2)))
# Step 1 elimination: 3x/2 = 6/(m+8), x^2/2 = 6/((m+7)(m+8))  =>  m = -4
xs = sp.Symbol("xs")
sol = sp.solve([sp.Rational(3, 2)*xs - 6/(m+8), xs**2/2 - 6/((m+7)*(m+8))], [xs, m], dict=True)
ok("Step 1: only m=-4", all(s[m] == -4 for s in sol) and len(sol) > 0)
# Jh for h = t(t-x)(t-x/2)
ok("J of t(t-x)(t-x/2) = t^2(t-x)^2/4", sp.expand(J(t*(t-x)*(t-x/2)) - t**2*(t-x)**2/4) == 0)
# Thm B Step 3 formula for H_j
d_, al, be = sp.symbols("d alpha beta")
for d in (2, 3):
    for jj in range(5):
        hB = t**d*(al + be*t)
        F = hB
        for _ in range(jj):
            F = J(F)
        val = L(F)
        claim = sp.factorial(d)/sp.factorial(n_+d+jj+1)*(al + (d+1)*be/(n_+d+jj+2))
        ok(f"Thm B H_j d={d} j={jj}", sp.simplify(sp.gammasimp(val - claim)) == 0)
# Step 3 monomial G_j formula
for d in (1, 2, 3):
    for jj in range(4):
        F = t**d*(t - y)
        for _ in range(jj):
            F = J(F)
        claim = sp.factorial(d)/sp.factorial(m+jj+d+1)*((d+1)/sp.Integer(1)/(m+d+jj+2) - y)
        ok(f"G_j monomial d={d} j={jj}", sp.simplify(sp.gammasimp(L(F, m) - claim)) == 0)
# Step 4: F = J^2 h / t^d for h = t^d (t-x)
for d in (1, 2):
    hS = t**d*(t - x)
    Fd = sp.cancel(J(J(hS))/t**d)
    ok(f"Step 4 F d={d}", sp.expand(Fd - t**2/(d+2)*(t/(d+3) - x/(d+1))) == 0)
    # S, P of monic orthogonal quadratic for t^d (1-t)^a
    a_ = sp.Symbol("a")
    S_, P_ = sp.symbols("S P")
    eqs = [sp.simplify(bracket(t**d*t**i*(t**2 - S_*t + P_), a_)) for i in range(2)]
    solSP = sp.solve(eqs, [S_, P_], dict=True)[0]
    ok(f"Step 4 S d={d}", sp.simplify(solSP[S_] - 2*(d+2)/(d+a_+4)) == 0)
    ok(f"Step 4 P d={d}", sp.simplify(solSP[P_] - (d+1)*(d+2)/((d+a_+3)*(d+a_+4))) == 0)
    k = sp.Rational(d+3, d+1)
    # the paper's linear relation (d+a+3)(d+3) = (d+2)(d+a+4), equivalent to S^2/P = (1+k)^2/k, and its root a = -1
    Sc = 2*(d+2)/(d+a_+4); Pc = (d+1)*(d+2)/((d+a_+3)*(d+a_+4))
    ok(f"Step 4 S^2/P = (1+k)^2/k <=> (d+a+3)(d+3)=(d+2)(d+a+4), d={d}",
       sp.simplify((Sc**2/Pc - (1+k)**2/k) - 4*(d+2)*((d+a_+3)*(d+3) - (d+2)*(d+a_+4))/((d+1)*(d+3)*(d+a_+4))) == 0)
    ok(f"Step 4 relation gives a=-1, d={d}", sp.solve((d+a_+3)*(d+3) - (d+2)*(d+a_+4), a_) == [-1])
    # pi_d formula and resultants
    pid = sum((-1)**i*sp.binomial(3, i)*sp.rf(d+nu+4, i)/sp.rf(d+1, i)*t**i for i in range(4))
    ok(f"pi_d orthogonal d={d}", all(sp.simplify(bracket(t**d*t**i*pid)) == 0 for i in range(3)))
    res = sp.factor(sp.resultant(sp.Poly(pid, t), sp.Poly(pid.subs(t, k*t), t)).as_expr())
    claim = (-(nu+5)**3*(nu+6)**2*(nu+7)*f/13824 if d == 1
             else -(nu+6)**3*(nu+7)**2*(nu+8)*e/132860250)
    ok(f"resultant pi_d(t), pi_d(kt), d={d}: {res}", sp.simplify(res - claim) == 0)
ok("f(nu) = g(nu-1)", sp.expand(f - g.subs(nu, nu-1)) == 0)
ok("f(8),f(9),g(7),g(8),e(3),e(4)",
   [f.subs(nu, 8), f.subs(nu, 9), g.subs(nu, 7), g.subs(nu, 8), e.subs(nu, 3), e.subs(nu, 4)]
   == [-774, 1344, -774, 1344, -24760, 9621])
ok("P10 positive coefficients", all(cf > 0 for cf in sp.Poly(P10, nu).all_coeffs()))
for name, pol in (("f", f), ("g", g), ("e", e), ("P10", P10)):
    ok(f"{name} has no root in 0..200", all(pol.subs(nu, i) != 0 for i in range(201)))
hG = t*(t-x)*(2*t-x)
ok("Jh geometric = t^2(t-x)^2/2", sp.expand(J(hG) - t**2*(t-x)**2/2) == 0)
print("part 1 done, %.1fs" % (time.time()-T0), flush=True)
if len(sys.argv) > 1 and sys.argv[1] == "quick":
    print("FAILURES:", ok.failed)
    sys.exit(0)

# ---------------- Part 2: geometric family, Appendix A ----------------
def harmless(expr):
    """Nonzero constant times a product of (nu + l), l a positive integer."""
    if expr.is_number:
        return expr != 0
    for fac, _ in sp.factor_list(expr)[1]:
        if not (sp.Poly(fac, nu).degree() == 1 and fac.free_symbols == {nu}):
            return False
        l = sp.solve(fac, nu)[0]
        if not (l.is_integer and -l >= 1):
            return False
    return True


def N(expr, var):
    num, den = sp.fraction(sp.factor(sp.together(expr)))
    if not den.has(x) and not den.has(y):
        assert harmless(den), ("denominator", den)
    P = sp.Poly(sp.expand(num), var)
    cont, prim = P.primitive()
    assert harmless(sp.factor(cont)), ("content", var, cont)
    return prim.as_expr(), den


def report(name, R):
    R = sp.factor(R)
    assert R != 0, name + " is identically zero"
    facs = sp.factor_list(R)[1]
    bad = [(fac, mult) for fac, mult in facs if not harmless(fac)]
    print(name, "non-harmless factors:", bad, flush=True)
    return bad

J2h = J(J(hG))

# (R1): psi is proportional to S = (t-y)(t-c8)(2t-x), the overlap gives L_1 = c8 L_0
ok("(t-y)(t-z)h = t(t-x)S", sp.expand((t-y)*(t-c8)*hG - t*(t-x)*(t-y)*(t-c8)*(2*t-x)) == 0)
B = [bracket(t**i*hG) for i in range(5)]
L = [bracket(t**i*(2*t-x)*J2h) for i in range(2)]
Cc = [L[0]*B[i+1] - L[1]*B[i] for i in range(3)]
for i in range(2):
    row = B[i+2] - (y+c8)*B[i+1] + y*c8*B[i]
    ok(f"C_(i+1) - y C_i = L0*row - (L1 - c8 L0)(B_(i+1) - y B_i), i={i}",
       sp.simplify(Cc[i+1] - y*Cc[i] - (L[0]*row - (L[1]-c8*L[0])*(B[i+1]-y*B[i]))) == 0)
Tdet = sp.Matrix(3, 3, lambda i, j: B[i+j]).det()
Om = Cc[0]*Cc[2] - Cc[1]**2
Ax, _ = N(Tdet, x)
Ox, _ = N(Om, x)
ok("deg_x Theta = 6, deg_x Omega = 10", (sp.Poly(Ax, x).degree(), sp.Poly(Ox, x).degree()) == (6, 10))
R1 = sp.resultant(sp.Poly(Ax, x), sp.Poly(Ox, x)).as_expr()
print("R1 resultant computed %.1fs" % (time.time()-T0), flush=True)
bad = report("R1", R1)
ok("R1 exceptional = f^2 g^2 P10",
   {sp.Poly(b[0], nu).monic(): b[1] for b in bad} ==
   {sp.Poly(f, nu).monic(): 2, sp.Poly(g, nu).monic(): 2, sp.Poly(P10, nu).monic(): 1})

# (R2), (R3): Theta_j and U_j^3 Delta_j, with U_j (t - Y) = U_j t - U_j + U_(j+1)
for jj, label, expect in ((1, "R2", {f: 1, g: 1}), (2, "R3", {g: 2})):
    U = [bracket((1-t)**i*hG) for i in range(jj, jj+3)]
    Tj, _ = N(U[0]*U[2] - U[1]**2, x)
    lin = sp.expand(U[0]*t - U[0] + U[1])
    Dj = sp.Matrix(3, 3, lambda i, k: bracket(t**(i+k+1)*(t-x)*lin)).det()
    Dx, den = N(Dj, x)
    assert not den.has(x), ("x in denominator", den)
    ok(label + " degrees (4, 9)", (sp.Poly(Tj, x).degree(), sp.Poly(Dx, x).degree()) == (4, 9))
    Rj = sp.resultant(sp.Poly(Tj, x), sp.Poly(Dx, x)).as_expr()
    bad = report(label, Rj)
    ok(label + " exceptional factors as claimed",
       {sp.Poly(b[0], nu).monic(): b[1] for b in bad} == {sp.Poly(k_, nu).monic(): v for k_, v in expect.items()})
print("FAILURES:", ok.failed, " total %.1fs" % (time.time()-T0))
