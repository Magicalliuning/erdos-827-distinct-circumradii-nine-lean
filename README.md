# Erdos Problem 827: n_4 <= 9 (Martinez-Roldan-Pensado 2015)

Pure-Mathlib Lean 4 formalization of `Erdos827.erdos_827.variants.n_four_le` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/827.lean).

## Overview

Unconditional pure-Mathlib Lean 4 formalization of `Erdos827.erdos_827.variants.n_four_le`: every configuration of 9 points in $\mathbb{R}^2$ in general position (no 3 collinear, no 4 concyclic) contains 4 points whose 4 triangles determine pairwise distinct circumradii.

## Proof Summary

Three non-collinear points lie on at most one circle, and at most two circles of a given radius pass through two distinct points $u, v$. Combined with no four points being concyclic, for each of the $\binom{9}{2} = 36$ chords $P = \{u, v\}$, the equal-circumradius pairs $\{w_1, w_2\} \subseteq X \setminus P$ are pairwise disjoint in the 7-point set $X \setminus P$, so there are at most $\lfloor 7/2 \rfloor = 3$ such pairs per chord. Since any bad 4-subset contains two triples sharing a chord with equal circumradius, at most $36 \times 3 = 108 < 126 = \binom{9}{4}$ four-subsets are bad.

## Verification

- Toolchain: `leanprover/lean4:v4.35.0`
- Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`
- Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`

```bash
lake build
./scripts/verify-comparator.sh
```
