# Erdős #263(i) · Irrationality sequences and reciprocal-sum growth

**v0.1.0 · Partial results in Lean 4**

Nicolas Fernando Martini <nmartini.dev@gmail.com> · [Apache-2.0](LICENSE)

[Erdős #263(i)](https://www.erdosproblems.com/263) asks whether every sequence of positive integers $b_n$ asymptotic to $A_n=2^{2^n}$ has an irrational sum of reciprocals. The unrestricted question remains open in the [sources checked on 2026-12-30](PRIOR_WORK.md).

One consequence of [Jumps.lean](Jumps.lean) is that $\sum_{n\ge0} 1/b_n$ is irrational whenever, for some fixed real $C\ge0$ and all sufficiently large $n$,

$$1-\frac{C}{n+1}\ \le\ \frac{b_n}{A_n}\ \le\ 1+\frac{1}{n+1}.$$

The choices inside this window can oscillate arbitrarily. For example, take $b_n=A_n$ on any subset of indices and $b_n=A_n+\lfloor A_n/(n+1)\rfloor$ elsewhere. This uses `irrational_of_window` with $C=0$. The window itself implies the required limit.

## Exact scope

The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/ErdosProblems/263.lean) uses natural indices starting at zero. Its strict predicate requires $A$ to be positive and strictly increasing. It quantifies over **all** $b:\mathbb N\to\mathbb N$ with positive terms and $A_n/b_n\to1$. There is no monotonicity condition on $b$. The reciprocal ratio in the original problem gives the same limit. The conclusion uses the real infinite sum in Lean.

[The alignment check](checks/Alignment.lean.in) compares both upstream definitions and the part (i) target with the pinned file. Lean verifies the equivalence of the strict target to the remaining universal assertion, using positivity and `Amono`. It also checks the small-record result with its extra premise visible. None of the restricted criteria below establishes that premise for every admissible sequence. Part (ii) concerns necessary root growth and is separate.

## Theorems in the Erdos263 namespace

Write $P_n=\prod_{j<n} b_j$, $H_n=P_n/b_n$, $J_n=H_{n+1}-H_n$, $r_n=\sum_{j\ge n}1/b_j$ and $s_j=b_j^2/b_{j+1}-1$. The irrationality criteria assume positivity and $A_n/b_n\to1$ except where the limit follows from the window.

| Theorem | Statement or role |
| --- | --- |
| `irrational_of_bounded_jumps` | An eventual upper bound on $J_n$ suffices, even if $H_n$ grows. |
| `irrational_of_small_records` | For each $\varepsilon>0$, eventually every $n$ admits $j<n$ with $J_n\le J_j+\varepsilon$. |
| `irrational_of_second_difference` | For every $\varepsilon>0$, eventually $J_{n+1}-J_n\le\varepsilon$. This implies the preceding test. |
| `irrational_of_window` | The displayed asymmetric bound suffices. |
| `irrational_of_prefix_envelope` | For each $\varepsilon>0$, arbitrarily late $n$ admit a positive common multiple $D$ of the earlier terms with $D s_j/(b_n-2)\le\varepsilon$ for every $j\ge n$. |
| `rational_forces_spikes` | Assuming a rational sum, eventually each $n$ admits a single $j\ge n$ such that $u s_j\ge1$ for every representation $r_n=u/v$ with natural $u,v$ and $v>0$. |
| `rational_forces_numerators_to_infinity` | Under the same rationality assumption, all such numerators eventually exceed any fixed natural bound. |
| `bounded_numerators` | For positive integer states with $U_{n+1}+V_n=b_nU_n$, $V_{n+1}=b_nV_n$ and eventually $b_n>1$, an eventual upper bound on the increments of $U$ implies eventual boundedness. |
| `no_sylvester` | The recurrence $b_{n+1}=b_n^2-b_n+1$ cannot hold eventually under the limit assumption. |
| `Amono`, `base_irrational` | Strict increase of $A$ and irrationality of the unperturbed sum. |

For a hypothetical rational sum with denominator $q$, the scaled tails $U_n=qP_nr_n$ are positive integers close to $qH_n$. The proof uses divisibility and the Chinese remainder theorem to exclude unbounded growth with bounded upward steps. A terminal Sylvester recurrence then contradicts the prescribed asymptotic. The two conditional theorems describe obstacles to finding a counterexample. They do not provide one.

## Reproduce the checks

Use a Git checkout on Linux with Bash, Git, curl, GNU core utilities, Python 3.10 or later, g++ with C++17 support and [Elan](https://github.com/leanprover/elan) on the path. Network access is needed for the pinned upstream file and initial dependencies. Run `./verify.sh` from the checkout.

The script checks [SHA256SUMS](SHA256SUMS) and file hygiene, obtains Mathlib build artifacts if missing, removes the local project build directory and builds `Jumps`. It replays the project module through `leanchecker` with one thread, checks statement alignment, inspects the dependencies of all 11 public theorems and runs the [six finite packets](packets/README.md) with planted faults. Dependency revisions and tracked changes are checked separately. Mathlib and the toolchain are trusted inputs, outside the local replay.

The [toolchain](lean-toolchain) is Lean 4.34.1. [The manifest](lake-manifest.json) pins Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The finite checks are independent of the Lean proof terms. They establish no conclusion about unbounded searches or all rational tails.
