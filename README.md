> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Induced Saturation Lower Bound for the 4-Element Poset N (Lean 4.37.1)

**Main result (machine-checked, zero Mathlib / zero `Std`):**

$$\mathrm{sat}^*(n, \mathcal{N}) \ge \left\lceil \frac{n + 6}{2} \right\rceil \quad \text{for all } n \ge 3.$$

More generally, for every $\mathcal{N}$-saturated family $\mathcal{F} \subseteq 2^{[n]}$ ($n \ge 3$), there exists a connected component $\mathcal{G}$ of the comparability graph on $\mathcal{F} \setminus \{\emptyset, [n]\}$ such that:

$$2|\mathcal{F}| \ge n + |\mathcal{G}| + 5 \ge n + 6.$$

In particular, if $\mathcal{F} \setminus \{\emptyset, [n]\}$ is connected, then $|\mathcal{F}| \ge n + 3$.

This unconditionally improves the linear lower bound of Ivan and Wang (2025, *SIAM J. Discrete Mathematics*, `arXiv:2511.08965v2`) from $(n + 6) / 4$ to $(n + 6) / 2$ (a **2.0x** multiplicative factor).

## Prior Art

| Year | Authors | Lower Bound | Upper Bound | Reference |
|---|---|---|---|---|
| 2017 | Ferrara, Kay, Kramer, Martin, Reiniger, Smith, Sullivan | $\log_2 n$ | $2n$ | `arXiv:1701.03010` |
| 2020 | Ivan | $\sqrt{n}$ | $2n$ | `arXiv:2003.01621` |
| 2022/2023 | Freschi, Piga, Sharifzadeh, Treglown | $2\sqrt{n}$ | $2n$ | `arXiv:2207.03974` |
| 2025 | Ivan, Wang | $(n + 6) / 4$ | $2n$ | *SIAM J. Discrete Math.*, `arXiv:2511.08965v2` |
| 2026 | This repository | $\lceil(n + 6) / 2\rceil$ | $2n$ (prior art) | `NSatLower.lean` |

Note: the upper bound $\mathrm{sat}^*(n, \mathcal{N}) \le 2n$ is cited from Ferrara et al. (2017) and is not formalized here. The conjectured value remains $\mathrm{sat}^*(n, \mathcal{N}) = 2n$ (Ivan and Wang 2025). At $n = 3$, exhaustive check gives $\mathrm{sat}^*(3, \mathcal{N}) = 6$ (matching the connected bound $n + 3$ and the upper bound $2n$).

## Proof Overview

Building on the butterfly-midpoint lemma and universal component points of Ivan and Wang (`arXiv:2511.08965v2`):

1. **Dual universal pair.** Inside any component $\mathcal{G}$ of $\mathcal{F} \setminus \{\emptyset, [n]\}$, pick a minimal universal midpoint $M \in \mathcal{G}$ and, in the complement family $\mathcal{F}'$ and dual component $\mathcal{G}'$, pick a minimal universal midpoint $M' \in \mathcal{G}'$ with $M' \subseteq [n] \setminus M$, so $M \subseteq [n] \setminus M'$.
2. **Outside bad witnesses.** For each bad singleton $i \in [n] \setminus M$ where $M \cup \{i\} \notin \mathcal{F}$ is maximal in some induced $\mathcal{N}$ of $\mathcal{F} \cup \{M \cup \{i\}\}$, Lemma 7 yields a distinct witness $X_i \in \mathcal{F}$ with $X_i \subset M \cup \{i\}$, $X_i \perp M$, and $i \in X_i$. Because $M$ is comparable to every set of $\mathcal{G}$, every $X_i$ lies strictly in $\mathcal{U} = \mathcal{F} \setminus (\mathcal{G} \cup \{\emptyset, [n]\})$. Thus $|\mathcal{I}_{\mathrm{bad}}^+| \le |\mathcal{F}| - |\mathcal{G}| - 2$, and dually $|\mathcal{I}_{\mathrm{bad}}^- \cap M| \le |\mathcal{F}| - |\mathcal{G}| - 2$.
3. **In-component good edges.** For each remaining $i \in [n] \setminus M$ (with $M \cup \{i\} \neq [n]$), the infinite-descent proof of Proposition 8 yields an $i$-edge $(S_i, S_i \cup \{i\})$ with **both endpoints in $\mathcal{G}$**, and dually inside $\mathcal{G}$ for each remaining $j \in M$ (with $M' \cup \{j\} \neq [n]$).
4. **In-component forest bound.** The edges across $[n] \setminus M$ and $M$ have pairwise distinct colors, so they form a forest on $\mathcal{G}$ (proved via minimum-index component representatives). Hence $|\mathcal{E}_{\mathcal{G}}| \le |\mathcal{G}| - 1$, giving
   $$n - 2(|\mathcal{F}| - |\mathcal{G}| - 2) \le |\mathcal{G}| - 1 \implies 2|\mathcal{F}| \ge n + |\mathcal{G}| + 5 \ge n + 6.$$
   The boundary cases $|M| = 1$ and $|M'| = 1$ are handled directly (giving $|\mathcal{U}| \ge 1$ via $[n] \setminus \{m\}$ and $2|\mathcal{F}| \ge n + |\mathcal{G}| + 5$).

## Exported Theorems (`NSatLower.lean`)

All verified with Lean `4.37.1`, `-DautoImplicit=false`, zero imports, zero `sorry`, zero `native_decide`, zero errors, and zero warnings:

- `NPosetSat.isN_gives_embedding`: exact injective order-embedding of the 4-element poset `(Fin 4, NRel)` into `(SetN n, sub)`.
- `NPosetSat.sat_N_ge_half_n_G_add_5`: for all $n \ge 3$ and $\mathcal{N}$-saturated $F$, there exists $X_0$ in `innerList F` with $1 \le |G|$, $|G| + 2 \le |F|$, and $n + |G| + 5 \le 2|F|$ (where $G = \mathrm{compList}\ F\ X_0$).
- `NPosetSat.sat_N_ge_half_n_add_3`: for all $n \ge 3$ and $\mathcal{N}$-saturated $F$, $n + 6 \le 2|F|$.
- `NPosetSat.connected_sat_N_ge_n_add_3`: for all $n \ge 3$ and $\mathcal{N}$-saturated $F$ whose comparability graph on $F \setminus \{\emptyset, [n]\}$ is connected, $n + 3 \le |F|$.

**Axioms:** all four theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Reproduce

```bash
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false NSatLower.lean
(cat NSatLower.lean; printf '\n#print axioms NPosetSat.isN_gives_embedding\n#print axioms NPosetSat.sat_N_ge_half_n_G_add_5\n#print axioms NPosetSat.sat_N_ge_half_n_add_3\n#print axioms NPosetSat.connected_sat_N_ge_n_add_3\n') | elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false --stdin
shasum -a 256 -c SHA256SUMS.txt
```

## Author and License

Jarett Dunn (`@staccoverflow`). Released under the MIT License (`LICENSE`).
