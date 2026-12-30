module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Set

/--
The ternary relation `r` holds triplewise on the set `s`
if `r x y z` for all *distinct* `x y z ∈ s`.
-/
protected def Triplewise {α : Type*} (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open scoped EuclideanGeometry

namespace EuclideanGeometry

/-- We say a subset `A` of points in the plane is non-trilinear
if it contains no three points that lie on the same line. -/
def NonTrilinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

/-- `NoFourConcyclic X` means that no four distinct points of `X` lie on a common circle. -/
def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬ Cospherical T

/-- A collection of points in $\mathbb{R}^2$ is in general position
if no three are collinear and no four lie on a circle. -/
def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

open EuclideanGeometry

namespace Erdos827

/-- The points of `S` lie on a circle of radius `r`. -/
def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

/-- Distinct triples of points of `S` never lie on circles of the same radius. -/
def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

/-- $n_k$: the least $m$ such that every set of $m$ points of $\mathbb{R}^2$ in general position
contains $k$ points whose $\binom{k}{3}$ triples determine circles of pairwise different radii. -/
noncomputable def n (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ X : Finset ℝ², X.card = m → InGeneralPosition (X : Set ℝ²) →
    ∃ Y ⊆ X, Y.card = k ∧ HasDistinctCircumradii Y}

end Erdos827

namespace Erdos827DistinctCircumradiiNine

open EuclideanGeometry Erdos827
open scoped EuclideanGeometry

private lemma dist_sq_eq (p c : ℝ²) :
    dist p c ^ 2 = (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Fin.sum_univ_two, Real.dist_eq]
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- At most two points in `ℝ²` lie at distance `r` from both `u` and `v` (`u ≠ v`). -/
private lemma two_centers_of_two_points {u v c₁ c₂ c₃ : ℝ²} {r : ℝ} (huv : u ≠ v)
    (hu1 : dist u c₁ = r) (hv1 : dist v c₁ = r)
    (hu2 : dist u c₂ = r) (hv2 : dist v c₂ = r)
    (hu3 : dist u c₃ = r) (hv3 : dist v c₃ = r) :
    c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃ := by
  let dx : ℝ := v 0 - u 0
  let dy : ℝ := v 1 - u 1
  let mx : ℝ := (u 0 + v 0) / 2
  let my : ℝ := (u 1 + v 1) / 2
  let D : ℝ := dx ^ 2 + dy ^ 2
  have hDpos : 0 < D := by
    by_contra hle
    have hD0 : dx ^ 2 + dy ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    exact huv (r2_ext (by linarith) (by linarith))
  let t (c : ℝ²) : ℝ := (-dy * (c 0 - mx) + dx * (c 1 - my)) / D
  have hchar : ∀ c : ℝ², dist u c = r → dist v c = r →
      c 0 = mx - dy * t c ∧ c 1 = my + dx * t c ∧ D * (t c) ^ 2 = r ^ 2 - D / 4 := by
    intro c hu hv
    have hu' : (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_eq, hu]
    have hv' : (v 0 - c 0) ^ 2 + (v 1 - c 1) ^ 2 = r ^ 2 := by
      rw [← dist_sq_eq, hv]
    have horth : dx * (c 0 - mx) + dy * (c 1 - my) = 0 := by
      dsimp only [dx, dy, mx, my]
      linarith
    have hDne : D ≠ 0 := hDpos.ne'
    have hDt : D * t c = -dy * (c 0 - mx) + dx * (c 1 - my) := mul_div_cancel₀ _ hDne
    have h0 : D * (c 0 - mx) = D * (-dy * t c) := by
      calc
        D * (c 0 - mx) = dx * (dx * (c 0 - mx) + dy * (c 1 - my)) -
            dy * (-dy * (c 0 - mx) + dx * (c 1 - my)) := by dsimp only [D]; ring
        _ = dx * 0 - dy * (D * t c) := by rw [horth, ← hDt]
        _ = D * (-dy * t c) := by ring
    have h1 : D * (c 1 - my) = D * (dx * t c) := by
      calc
        D * (c 1 - my) = dy * (dx * (c 0 - mx) + dy * (c 1 - my)) +
            dx * (-dy * (c 0 - mx) + dx * (c 1 - my)) := by dsimp only [D]; ring
        _ = dy * 0 + dx * (D * t c) := by rw [horth, ← hDt]
        _ = D * (dx * t c) := by ring
    have hc0 : c 0 = mx - dy * t c := by
      have := mul_left_cancel₀ hDne h0
      linarith
    have hc1 : c 1 = my + dx * t c := by
      have := mul_left_cancel₀ hDne h1
      linarith
    refine ⟨hc0, hc1, ?_⟩
    have hsum : (u 0 - c 0) ^ 2 + (u 1 - c 1) ^ 2 = D / 4 + D * (t c) ^ 2 := by
      rw [hc0, hc1]
      dsimp only [D, dx, dy, mx, my]
      ring
    linarith
  have h1 := hchar c₁ hu1 hv1
  have h2 := hchar c₂ hu2 hv2
  have h3 := hchar c₃ hu3 hv3
  have ht12 : (t c₁) ^ 2 = (t c₂) ^ 2 := mul_left_cancel₀ hDpos.ne' (by linarith [h1.2.2, h2.2.2])
  have ht13 : (t c₁) ^ 2 = (t c₃) ^ 2 := mul_left_cancel₀ hDpos.ne' (by linarith [h1.2.2, h3.2.2])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht12 with heq12 | hneg12
  · exact Or.inl (r2_ext (by rw [h1.1, h2.1, heq12]) (by rw [h1.2.1, h2.2.1, heq12]))
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht13 with heq13 | hneg13
    · exact Or.inr (Or.inl (r2_ext (by rw [h1.1, h3.1, heq13]) (by rw [h1.2.1, h3.2.1, heq13])))
    · have heq23 : t c₂ = t c₃ := by linarith
      exact Or.inr (Or.inr (r2_ext (by rw [h2.1, h3.1, heq23]) (by rw [h2.2.1, h3.2.1, heq23])))

/-- Three non-collinear points in `ℝ²` have nonzero determinant `(v - u) × (w - u)`. -/
private lemma det_ne_zero_of_not_collinear {u v w : ℝ²} (huv : u ≠ v)
    (hnc : ¬ Collinear ℝ ({u, v, w} : Set ℝ²)) :
    (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0 := by
  intro hdet
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨u, v - u, fun p hp => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | hp
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · rw [hp]
    by_cases h0 : v 0 - u 0 ≠ 0
    · refine ⟨(w 0 - u 0) / (v 0 - u 0), ?_⟩
      apply r2_ext
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        have := div_mul_cancel₀ (w 0 - u 0) h0
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        have hmul : (w 0 - u 0) * (v 1 - u 1) = (v 0 - u 0) * (w 1 - u 1) := by linarith
        have : (w 0 - u 0) / (v 0 - u 0) * (v 1 - u 1) = w 1 - u 1 := by
          rw [div_mul_eq_mul_div, hmul, mul_div_cancel_left₀ _ h0]
        linarith
    · push Not at h0
      have h1 : v 1 - u 1 ≠ 0 := by
        intro h1
        exact huv (r2_ext (by linarith) (by linarith))
      refine ⟨(w 1 - u 1) / (v 1 - u 1), ?_⟩
      apply r2_ext
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        have hw0 : w 0 - u 0 = 0 := by
          have : (v 1 - u 1) * (w 0 - u 0) = 0 := by
            rw [h0] at hdet
            linarith
          exact (mul_eq_zero.mp this).resolve_left h1
        rw [h0, mul_zero, zero_add]
        linarith
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        have := div_mul_cancel₀ (w 1 - u 1) h1
        linarith

/-- Three non-collinear points in `ℝ²` lie on circles of at most one radius. -/
private lemma unique_radius_of_not_collinear {u v w : ℝ²} (huv : u ≠ v)
    (hnc : ¬ Collinear ℝ ({u, v, w} : Set ℝ²)) {r₁ r₂ : ℝ}
    (h1 : OnCircleOfRadius {u, v, w} r₁) (h2 : OnCircleOfRadius {u, v, w} r₂) :
    r₁ = r₂ := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  have hu1 : (u 0 - c₁ 0) ^ 2 + (u 1 - c₁ 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_eq, hc₁ u (by simp)]
  have hv1 : (v 0 - c₁ 0) ^ 2 + (v 1 - c₁ 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_eq, hc₁ v (by simp)]
  have hw1 : (w 0 - c₁ 0) ^ 2 + (w 1 - c₁ 1) ^ 2 = r₁ ^ 2 := by
    rw [← dist_sq_eq, hc₁ w (by simp)]
  have hu2 : (u 0 - c₂ 0) ^ 2 + (u 1 - c₂ 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_eq, hc₂ u (by simp)]
  have hv2 : (v 0 - c₂ 0) ^ 2 + (v 1 - c₂ 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_eq, hc₂ v (by simp)]
  have hw2 : (w 0 - c₂ 0) ^ 2 + (w 1 - c₂ 1) ^ 2 = r₂ ^ 2 := by
    rw [← dist_sq_eq, hc₂ w (by simp)]
  have eq1 : (v 0 - u 0) * (c₁ 0 - c₂ 0) + (v 1 - u 1) * (c₁ 1 - c₂ 1) = 0 := by linarith
  have eq2 : (w 0 - u 0) * (c₁ 0 - c₂ 0) + (w 1 - u 1) * (c₁ 1 - c₂ 1) = 0 := by linarith
  have hdet := det_ne_zero_of_not_collinear huv hnc
  have hc0 : c₁ 0 - c₂ 0 = 0 := by
    have hmul : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) * (c₁ 0 - c₂ 0) = 0 := by
      calc
        ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) * (c₁ 0 - c₂ 0)
            = (w 1 - u 1) * ((v 0 - u 0) * (c₁ 0 - c₂ 0) + (v 1 - u 1) * (c₁ 1 - c₂ 1)) -
              (v 1 - u 1) * ((w 0 - u 0) * (c₁ 0 - c₂ 0) + (w 1 - u 1) * (c₁ 1 - c₂ 1)) := by ring
        _ = 0 := by rw [eq1, eq2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hc1 : c₁ 1 - c₂ 1 = 0 := by
    have hmul : ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) * (c₁ 1 - c₂ 1) = 0 := by
      calc
        ((v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0)) * (c₁ 1 - c₂ 1)
            = -(w 0 - u 0) * ((v 0 - u 0) * (c₁ 0 - c₂ 0) + (v 1 - u 1) * (c₁ 1 - c₂ 1)) +
              (v 0 - u 0) * ((w 0 - u 0) * (c₁ 0 - c₂ 0) + (w 1 - u 1) * (c₁ 1 - c₂ 1)) := by ring
        _ = 0 := by rw [eq1, eq2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hdet
  have hceq : c₁ = c₂ := r2_ext (by linarith) (by linarith)
  rw [← hc₁ u (by simp), ← hc₂ u (by simp), hceq]

theorem main : n 4 ≤ 9 := by
  classical
  refine Nat.sInf_le ?_
  intro X hX hGP
  rcases hGP with ⟨hNonTri, hNoFour⟩
  by_contra hnone
  push Not at hnone
  -- Define bad pairs Q ⊆ X \ P for each chord P ⊆ X of size 2
  let isBadPair (P Q : Finset ℝ²) : Prop :=
    ∃ r : ℝ, ∃ w₁ w₂ : ℝ², w₁ ≠ w₂ ∧ Q = {w₁, w₂} ∧
      OnCircleOfRadius (insert w₁ P) r ∧ OnCircleOfRadius (insert w₂ P) r
  let badPairs (P : Finset ℝ²) : Finset (Finset ℝ²) :=
    ((X \ P).powersetCard 2).filter (isBadPair P)
  -- Key bound: for each chord P of size 2 in X, badPairs P has cardinality ≤ 3.
  have hbad_le_three : ∀ P ∈ X.powersetCard 2, (badPairs P).card ≤ 3 := by
    intro P hP
    obtain ⟨hPX, hPcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hPcard
    have huX : u ∈ (X : Set ℝ²) := hPX (by simp)
    have hvX : v ∈ (X : Set ℝ²) := hPX (by simp)
    have hdisj : Set.PairwiseDisjoint (badPairs {u, v} : Set (Finset ℝ²)) id := by
      intro Q₁ hQ₁ Q₂ hQ₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw1 hw2
      dsimp only [id] at hw1 hw2
      obtain ⟨hQ1_sub, r₁, a₁, a₂, ha12, hQ1_eq, hc1a, hc1b⟩ :=
        Finset.mem_filter.mp hQ₁
      obtain ⟨hQ2_sub, r₂, b₁, b₂, hb12, hQ2_eq, hc2a, hc2b⟩ :=
        Finset.mem_filter.mp hQ₂
      have hQ1_sdiff := (Finset.mem_powersetCard.mp hQ1_sub).1
      have hQ2_sdiff := (Finset.mem_powersetCard.mp hQ2_sub).1
      -- Extract the other elements a ≠ w in Q₁ and b ≠ w in Q₂
      have hQ1_w : ∃ a : ℝ², a ≠ w ∧ Q₁ = {w, a} ∧
          OnCircleOfRadius {w, u, v} r₁ ∧ OnCircleOfRadius {a, u, v} r₁ := by
        rw [hQ1_eq] at hw1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
        rcases hw1 with rfl | rfl
        · exact ⟨a₂, ha12.symm, hQ1_eq, hc1a, hc1b⟩
        · exact ⟨a₁, ha12, by rw [hQ1_eq, Finset.pair_comm], hc1b, hc1a⟩
      have hQ2_w : ∃ b : ℝ², b ≠ w ∧ Q₂ = {w, b} ∧
          OnCircleOfRadius {w, u, v} r₂ ∧ OnCircleOfRadius {b, u, v} r₂ := by
        rw [hQ2_eq] at hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
        rcases hw2 with rfl | rfl
        · exact ⟨b₂, hb12.symm, hQ2_eq, hc2a, hc2b⟩
        · exact ⟨b₁, hb12, by rw [hQ2_eq, Finset.pair_comm], hc2b, hc2a⟩
      obtain ⟨a, haw, hQ1w, hw_c1, ha_c1⟩ := hQ1_w
      obtain ⟨b, hbw, hQ2w, hw_c2, hb_c2⟩ := hQ2_w
      have hab : a ≠ b := fun h => hne (by rw [hQ1w, hQ2w, h])
      have hw_sd : w ∈ X \ {u, v} := hQ1_sdiff (by rw [hQ1w]; simp)
      have ha_sd : a ∈ X \ {u, v} := hQ1_sdiff (by rw [hQ1w]; simp)
      have hb_sd : b ∈ X \ {u, v} := hQ2_sdiff (by rw [hQ2w]; simp)
      have hwX : w ∈ (X : Set ℝ²) := (Finset.mem_sdiff.mp hw_sd).1
      have haX : a ∈ (X : Set ℝ²) := (Finset.mem_sdiff.mp ha_sd).1
      have hbX : b ∈ (X : Set ℝ²) := (Finset.mem_sdiff.mp hb_sd).1
      have hwu : w ≠ u := fun h => (Finset.mem_sdiff.mp hw_sd).2 (by simp [h])
      have hwv : w ≠ v := fun h => (Finset.mem_sdiff.mp hw_sd).2 (by simp [h])
      have hau : a ≠ u := fun h => (Finset.mem_sdiff.mp ha_sd).2 (by simp [h])
      have hav : a ≠ v := fun h => (Finset.mem_sdiff.mp ha_sd).2 (by simp [h])
      have hbu : b ≠ u := fun h => (Finset.mem_sdiff.mp hb_sd).2 (by simp [h])
      have hbv : b ≠ v := fun h => (Finset.mem_sdiff.mp hb_sd).2 (by simp [h])
      -- Uniqueness of circumradius for {u, v, w} gives r₁ = r₂
      have hnc : ¬ Collinear ℝ ({u, v, w} : Set ℝ²) := hNonTri huX hvX hwX huv hwv.symm hwu.symm
      have hw_c1' : OnCircleOfRadius {u, v, w} r₁ := by
        have heq : ({u, v, w} : Finset ℝ²) = {w, u, v} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq]
      have hw_c2' : OnCircleOfRadius {u, v, w} r₂ := by
        have heq : ({u, v, w} : Finset ℝ²) = {w, u, v} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        rwa [heq]
      have hr : r₁ = r₂ := unique_radius_of_not_collinear huv hnc hw_c1' hw_c2'
      subst hr
      obtain ⟨c_w, hcw⟩ := hw_c1
      obtain ⟨c_a, hca⟩ := ha_c1
      obtain ⟨c_b, hcb⟩ := hb_c2
      have htwo := two_centers_of_two_points huv
        (hcw u (by simp)) (hcw v (by simp))
        (hca u (by simp)) (hca v (by simp))
        (hcb u (by simp)) (hcb v (by simp))
      have four_concyclic : ∀ {x y : ℝ²} {c : ℝ²},
          x ∈ (X : Set ℝ²) → y ∈ (X : Set ℝ²) →
          x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
          dist u c = r₁ → dist v c = r₁ → dist x c = r₁ → dist y c = r₁ → False := by
        intro x y c hxX hyX hxy hxu hxv hyu hyv hdu hdv hdx hdy
        let T : Finset ℝ² := {u, v, x, y}
        have hTcard : T.card = 4 := by
          simp [T, huv, hxu.symm, hxv.symm, hyu.symm, hyv.symm, hxy]
        have hTsub : (T : Set ℝ²) ⊆ (X : Set ℝ²) := by
          intro p hp
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> assumption
        have hTcosp : Cospherical (T : Set ℝ²) := by
          refine ⟨c, r₁, fun p hp => ?_⟩
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> assumption
        exact hNoFour (T : Set ℝ²) hTsub (by rw [Set.ncard_coe_finset, hTcard]) hTcosp
      rcases htwo with hwa | hwb | hab_c
      · exact four_concyclic hwX haX haw.symm hwu hwv hau hav
          (hcw u (by simp)) (hcw v (by simp)) (hcw w (by simp)) (hwa ▸ hca a (by simp))
      · exact four_concyclic hwX hbX hbw.symm hwu hwv hbu hbv
          (hcw u (by simp)) (hcw v (by simp)) (hcw w (by simp)) (hwb ▸ hcb b (by simp))
      · exact four_concyclic haX hbX hab hau hav hbu hbv
          (hca u (by simp)) (hca v (by simp)) (hca a (by simp)) (hab_c ▸ hcb b (by simp))
    have hcard_union : 2 * (badPairs {u, v}).card = ((badPairs {u, v}).biUnion id).card := by
      rw [Finset.card_biUnion hdisj]
      calc
        2 * (badPairs {u, v}).card = ∑ _Q ∈ badPairs {u, v}, 2 := by simp [mul_comm]
        _ = ∑ Q ∈ badPairs {u, v}, Q.card :=
          Finset.sum_congr rfl fun Q hQ => ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2).symm
    have hsub_sdiff : (badPairs {u, v}).biUnion id ⊆ X \ {u, v} := by
      intro x hx
      obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1 hxQ
    have hsdiff_card : (X \ {u, v}).card = 7 := by
      rw [Finset.card_sdiff_of_subset hPX, hX, Finset.card_pair huv]
    have hle := Finset.card_le_card hsub_sdiff
    omega
  -- Every 4-subset Y of X is of the form P ∪ Q for some P ∈ X.powersetCard 2 and Q ∈ badPairs P
  have hcover : X.powersetCard 4 ⊆
      (X.powersetCard 2).biUnion (fun P => (badPairs P).image (fun Q => P ∪ Q)) := by
    intro Y hY
    obtain ⟨hYX, hYcard⟩ := Finset.mem_powersetCard.mp hY
    have hnot := hnone Y hYX hYcard
    unfold HasDistinctCircumradii at hnot
    push Not at hnot
    obtain ⟨T, hTY, T', hT'Y, hT3, hT'3, hTT', r, hrT, hrT'⟩ := hnot
    let P : Finset ℝ² := T ∩ T'
    have hPcard : P.card = 2 := by
      have hunion_sub : T ∪ T' ⊆ Y := Finset.union_subset hTY hT'Y
      have hunion_le : (T ∪ T').card ≤ 4 := hYcard ▸ Finset.card_le_card hunion_sub
      have hinc := Finset.card_union_add_card_inter T T'
      have hP_lt3 : P.card < 3 := by
        by_contra hge
        have heq1 : P = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have heq2 : P = T' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hTT' (heq1.symm.trans heq2)
      have hP_def : P.card = (T ∩ T').card := rfl
      omega
    have hTP_card : (T \ P).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_inter T T'
      have hsd : T \ P = T \ T' := by ext x; simp [P]
      have hP_def : P.card = (T ∩ T').card := rfl
      rw [hsd]
      omega
    have hT'P_card : (T' \ P).card = 1 := by
      have hsum := Finset.card_sdiff_add_card_inter T' T
      have hsd : T' \ P = T' \ T := by ext x; simp [P]
      have hcomm : (T' ∩ T).card = 2 := by rw [Finset.inter_comm]; exact hPcard
      rw [hsd]
      omega
    obtain ⟨w₁, hw1_eq⟩ := Finset.card_eq_one.mp hTP_card
    obtain ⟨w₂, hw2_eq⟩ := Finset.card_eq_one.mp hT'P_card
    have hw1_in : w₁ ∈ T \ P := by rw [hw1_eq]; simp
    have hw2_in : w₂ ∈ T' \ P := by rw [hw2_eq]; simp
    have hw12 : w₁ ≠ w₂ := by
      rintro rfl
      have h1 : w₁ ∈ T := (Finset.mem_sdiff.mp hw1_in).1
      have h2 : w₁ ∈ T' := (Finset.mem_sdiff.mp hw2_in).1
      exact (Finset.mem_sdiff.mp hw1_in).2 (Finset.mem_inter.mpr ⟨h1, h2⟩)
    have hT_eq : insert w₁ P = T := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact (Finset.mem_sdiff.mp hw1_in).1
        · exact Finset.inter_subset_left hx
      · intro hx
        by_cases hxP : x ∈ P
        · exact Or.inr hxP
        · have : x ∈ T \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
          rw [hw1_eq, Finset.mem_singleton] at this
          exact Or.inl this
    have hT'_eq : insert w₂ P = T' := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact (Finset.mem_sdiff.mp hw2_in).1
        · exact Finset.inter_subset_right hx
      · intro hx
        by_cases hxP : x ∈ P
        · exact Or.inr hxP
        · have : x ∈ T' \ P := Finset.mem_sdiff.mpr ⟨hx, hxP⟩
          rw [hw2_eq, Finset.mem_singleton] at this
          exact Or.inl this
    let Q : Finset ℝ² := {w₁, w₂}
    have hPQ_eq : P ∪ Q = Y := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_union.mp hx with hxP | hxQ
        · exact hTY (Finset.inter_subset_left hxP)
        · simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
          rcases hxQ with rfl | rfl
          · exact hTY (Finset.mem_sdiff.mp hw1_in).1
          · exact hT'Y (Finset.mem_sdiff.mp hw2_in).1
      · have hdisjPQ : Disjoint P Q := by
          rw [Finset.disjoint_right]
          intro x hx
          simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (Finset.mem_sdiff.mp hw1_in).2
          · exact (Finset.mem_sdiff.mp hw2_in).2
        rw [Finset.card_union_of_disjoint hdisjPQ, hPcard, Finset.card_pair hw12, hYcard]
    refine Finset.mem_biUnion.mpr ⟨P, Finset.mem_powersetCard.mpr
      ⟨Finset.inter_subset_left.trans (hTY.trans hYX), hPcard⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨Q, ?_, hPQ_eq⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hw12⟩,
      r, w₁, w₂, hw12, rfl, hT_eq.symm ▸ hrT, hT'_eq.symm ▸ hrT'⟩
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_sdiff.mpr ⟨hYX (hTY (Finset.mem_sdiff.mp hw1_in).1),
        (Finset.mem_sdiff.mp hw1_in).2⟩
    · exact Finset.mem_sdiff.mpr ⟨hYX (hT'Y (Finset.mem_sdiff.mp hw2_in).1),
        (Finset.mem_sdiff.mp hw2_in).2⟩
  -- Compare cardinalities: 126 ≤ 36 * 3 = 108, contradiction!
  have h126 : (X.powersetCard 4).card = 126 := by
    rw [Finset.card_powersetCard, hX]
    decide
  have h36 : (X.powersetCard 2).card = 36 := by
    rw [Finset.card_powersetCard, hX]
    decide
  have hle : (X.powersetCard 4).card ≤
      ∑ P ∈ X.powersetCard 2, ((badPairs P).image (fun Q => P ∪ Q)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hle2 : (∑ P ∈ X.powersetCard 2, ((badPairs P).image (fun Q => P ∪ Q)).card) ≤
      ∑ _P ∈ X.powersetCard 2, 3 :=
    Finset.sum_le_sum fun P hP => Finset.card_image_le.trans (hbad_le_three P hP)
  have hsum3 : (∑ _P ∈ X.powersetCard 2, 3) = 108 := by
    simp [h36]
  omega

end Erdos827DistinctCircumradiiNine
