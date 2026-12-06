# OEIS A226163 Formalization (Lean 4)

Self-contained Lean 4 formalization and proof of Zhi-Wei Sun's conjecture on
[OEIS A226163](https://oeis.org/A226163), packaged for verification by Lean's `lake comparator`
and the [Palomar Registry](https://palomar-registry.org/).

## Statement

The definitions `legendreMatrix`, `a` and the theorem statement in [`Challenge.lean`](Challenge.lean)
are copied verbatim from
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/e1528c85e79cbeb98f16943eeef9079c068c79e7/FormalConjectures/OEIS/226163.lean)
(Apache-2.0, commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`).

For every $n \ge 2$, let $p = p_n$ be the $n$-th prime, $m = (p - 1) / 2$, and $C = m!$, and let
$M_p$ be the $m \times m$ matrix with $(i, j)$-entry $\left(\frac{i^2 - C j}{p}\right)$ for
$1 \le i, j \le m$:

- **`OeisA226163.conjecture`**: $\det(M_p) = 0 \iff p_n \equiv 3 \pmod 4$.

## Proof Overview

In [`Solution.lean`](Solution.lean):

1. **Case $p \equiv 1 \pmod 4$ ($\det M_p \ne 0$):** By Euler's criterion,
   $(M_p)_{i,j} \equiv (i^2 - C j)^m \pmod p$. Since $(i^2)^m \equiv 1 \pmod p$, expanding via
   the binomial theorem factors $M_p \bmod p$ as $V_{\mathrm{sq}} \cdot D \cdot W$, where
   $V_{\mathrm{sq}}$ is the Vandermonde matrix on $\{1^2, \dots, m^2\}$, $D$ is diagonal with
   nonzero entries, and $W$ (up to row permutation) has determinant
   $(1 - C^{m+1}) \det(V(1, \dots, m))$. Wilson's theorem gives $C^2 \equiv -1 \pmod p$ (since
   $m$ is even), so $(C^{m+1})^2 \equiv -1 \not\equiv 1 \pmod p$, forcing $\det M_p \not\equiv 0 \pmod p$.
2. **Case $p \equiv 3 \pmod 4$ ($\det M_p = 0$):** Here $m$ is odd and $\chi(-1) = -1$. Mapping
   $j \mapsto \chi(j) j$ bijects $\{1, \dots, m\}$ onto the quadratic residues mod $p$, giving
   Mordell's congruence $C \equiv \prod_{j=1}^m \chi(j) \pmod p$. Hence
   $\prod_{j=1}^m \chi(C j) = (\prod_j \chi(j))^{m+1} = 1$, so the set $U$ of columns with
   $\chi(C j) = +1$ has odd cardinality. Permuting columns converts $M_p$ over $\mathbb{Q}$ into
   a column split of $S_0(x, y) = \chi(x - y)$ (skew-symmetric) and $S_1(x, y) = \chi(x + y)$
   (symmetric), which commute via the involution $z \mapsto x y z^{-1}$ on quadratic residues.
   Perturbing $S_1 \mapsto S_1 + t I$ yields an invertible symmetric matrix commuting with $S_0$
   outside finitely many $t \in \mathbb{Q}$, reducing the determinant to an odd-order principal
   minor of the skew-symmetric matrix $(S_1 + t I)^{-1} S_0$, which vanishes identically in $t$
   and hence at $t = 0$.

## Building and Verifying

```bash
lake exe cache get
lake --wfail build Solution
lake comparator --config comparator.json
```

`OeisA226163.conjecture` depends strictly on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Attribution and AI Disclosure

- Problem source: Zhi-Wei Sun, [OEIS A226163](https://oeis.org/A226163) (Aug 13, 2013).
- Independent prior proof: T. Adamczewski, *OEIS Open: How many conjectures can language models turn
  into theorems?*, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) (2026).
- Statement formalization: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
  (Apache-2.0).
- Proof & packaging: Developed by Ninjaxin with AI coding-agent assistance; see
  [`formalization.yaml`](formalization.yaml) for full provenance and automation details.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
