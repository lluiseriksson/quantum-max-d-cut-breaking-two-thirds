# Breaking 2/3 for Quantum Max-3-Cut, Exact SU(d) Complete Bipartite Spectra, and the Local-Block Barrier

Companion verification repository for **`ARR-2026-C5ZTZNWKWWW7Y2XW`** on [`airr.science`](https://airr.science/papers/ARR-2026-C5ZTZNWKWWW7Y2XW/).

## Verified Theorems
1. **Breaking 2/3 for Quantum Max-3-Cut (`alpha_3 >= 67079/100000 = 0.67079 > 2/3`):** Coupled $SU(3)$ Gram + Jucys–Murphy star SDP (`SDP_Star^(3)`), integral-free Plackett closed form for $P_{\mathrm{same}}^{(3)}(t)$, strict concavity proof, and universal $S^{(2,1,1)}$ chord-safe rational blocks ($R_{C_4}, R_{P_4}$) over half-integral $2$-matchings ($c_3 = 4/11$).
2. **New Combinatorial Record for Quantum Max-4-Cut (`alpha_4 >= 5/8 = 0.625`):** Purely combinatorial $O(n^3)$ algorithm using $S^{(2,1,1,1)}$ rational $C_5$ block ($R_{C_5}^{(4)}$) and half-integral $M_A/M_B$ decomposition ($f_4 = 3/5$).
3. **Sharp Local-Block Barrier & Arboricity Dichotomy:** On high-girth $(d-1)$-regular graphs, $\mathrm{SDP}_{\mathrm{Star}}^{(d)}(G) = |E|$ while every size-$\le k < \mathrm{girth}$ block-factorized state gets $\le (\frac{1}{2}+\frac{1}{d-1})|E|$ (and size-$\le d$ Slater blocks get $\le (\frac{1}{2}+\frac{1}{2d}+\frac{1}{d^2})|E|$); conversely, graphs of arboricity $a$ achieve $\liminf_{d\to\infty}\alpha_d \ge \frac{1}{2}+\frac{1}{4a} > \frac{1}{2}$ (and $\ge \frac{3}{4}-\frac{1}{4d}$ on all forests).
4. **Exact Complete Bipartite $SU(d)$ Spectra:** Unconditional $\mathrm{GL}(3)$ rigidity $\mathrm{OPT}^{(3)}(K_{a,b}) \le (ab+\max(a,b))/2$ and $\mathrm{OPT}^{(3)}(K_{m,m}) = \mathrm{OPT}^{(2)}(K_{m,m}) = m(m+1)/2$ for all $m \ge 1$, plus the exact all-$d$ balanced law $\mathrm{OPT}^{(d)}(K_{d-1,d-1}) = \lceil \frac{3}{4}(d-1)^2 \rceil$ for all $d \ge 2$.

## Reproducibility
```bash
# 1. AST-audited zero-float stdlib Python verifier
python3 verify_zero_float.py

# 2. Standalone Init-only Lean 4.36.0 formalization (0 sorry, 0 Lean.ofReduceBool)
cd lean && lake build && lake env lean QMaxDCutCert/AuditAxioms.lean
```
