# Exact quantitative verification

The paper is analytical. No finite energy grid, floating-point experiment,
native reduction or external numerical oracle supports a proof. Arithmetic
tactics and imported analytic theorems construct terms checked by the
pinned Lean kernel. All transcendental functions are exact real/complex
functions.

| Quantity | Kernel-checked content |
|---|---|
| Construction | lambda3=1/8, q3=512, m3=64, h3=3/512; actual block sums, integrals and variations |
| Real-p cost | Summability for every finite real p>1; actual Lp/ellp integrals and norm limits |
| Rotation powers | All integer powers bounded by sqrt((1+eta)/(1-eta)), eta<1 |
| Discrete gap growth | Phase distance <=lambda/4 gives exp(lambda*r/8) lower growth |
| Continuum gap growth | Compact regular phase window gives the stated uniform exponential lower growth |
| Spatial comparison | D=1+actual half-line essential supremum of abs(V)+R; exp(D*distance) and exp(2D) bounds |
| Observation | Actual homogeneous constant512 and inhomogeneous constant1024*(1+M)^2 estimates |
| Full-period bad set | Exact measure2*arcsin(epsilon)/q for every integer period and epsilon in[0,1] |
| Period count | Exact floor cover with card<=q*(b-a)/pi+2 |
| Hyperbolic parameter | gamma=arcosh(abs(Delta))>0, sinh(gamma)^2=Delta^2-1, full signed exp(+-gamma) spectrum |
| Every gap | Inner radius r/C, full outer radius pi*s/(2c), exponent r/2 and centre spacing pi/C..pi/c |
| Uniform model scales | c=c0*q,C=C0*q,r=w*lambda,s=K*lambda give literal lambda/q widths and1/q spacing |
| Actual Bloch packets | Genuine weak-H2 domain, mass>=(N+1)*positive_cell_mass and residual bounded independently of N |

Every norm in the source spectral conclusions is the Euclidean induced
operator norm. Auxiliary row norms are explicitly identified and connected
by proved identities/inequalities. The matrix exponential is its convergent
series and is identified with the actual ODE solution.

Lean `4.35.0`, compiler `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` and
Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned. The exact
commands are in `COMMANDS.md`; actual versions, executable hashes and all
checking outputs are retained in the current verification receipt/logs.
