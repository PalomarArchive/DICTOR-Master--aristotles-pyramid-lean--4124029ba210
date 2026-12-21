module

public import Mathlib

@[expose] public section

/-!
# A point of a corner hull that attains the maximum of a linear form lies in the hull of the corners attaining it
(roadmap L2.1, DICTO 11 Dec 2026: "start l2"). With Claude (Anthropic).
-/

open Set Finset

theorem mem_convexHull_tight {E : Type*} [AddCommGroup E] [Module ℝ E] {κ : Type*} [Fintype κ] (p : κ → E)
    (f : E →ₗ[ℝ] ℝ) (c : ℝ) (hle : ∀ k, f (p k) ≤ c) {x : E} (hx : x ∈ convexHull ℝ (range p)) (hfx : f x = c) :
    x ∈ convexHull ℝ (p '' {k | f (p k) = c}) := by
  classical
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, rfl⟩ := hx
  -- the weights on corners below the plane vanish
  have hval : f (s.affineCombination ℝ p w) = ∑ k ∈ s, w k * f (p k) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, map_sum]; simp [map_smul, smul_eq_mul]
  have hzero : ∀ k ∈ s, f (p k) < c → w k = 0 := by
    intro k hk hlt
    by_contra hne
    have hpos : 0 < w k := lt_of_le_of_ne (hw0 k hk) (Ne.symm hne)
    have : ∑ j ∈ s, w j * f (p j) < ∑ j ∈ s, w j * c := by
      apply Finset.sum_lt_sum
      · intro j hj; exact mul_le_mul_of_nonneg_left (hle j) (hw0 j hj)
      · exact ⟨k, hk, mul_lt_mul_of_pos_left hlt hpos⟩
    rw [← Finset.sum_mul, hw1, one_mul, ← hval, hfx] at this
    exact lt_irrefl _ this
  -- restrict to the tight corners
  let t := s.filter fun k => f (p k) = c
  have hsplit : s.affineCombination ℝ p w = t.affineCombination ℝ p w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    have ht1 : ∑ k ∈ t, w k = 1 := by
      rw [← hw1, ← Finset.sum_filter_add_sum_filter_not s (fun k => f (p k) = c)]
      have : ∑ k ∈ s.filter (fun k => ¬ f (p k) = c), w k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [Finset.mem_filter] at hk; exact hzero k hk.1 (lt_of_le_of_ne (hle k) hk.2)
      rw [this, add_zero]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ht1, ← Finset.sum_filter_add_sum_filter_not s (fun k => f (p k) = c)]
    have : ∑ k ∈ s.filter (fun k => ¬ f (p k) = c), w k • p k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_filter] at hk; rw [hzero k hk.1 (lt_of_le_of_ne (hle k) hk.2), zero_smul]
    rw [this, add_zero]
  rw [hsplit]
  have ht1 : ∑ k ∈ t, w k = 1 := by
    rw [← hw1, ← Finset.sum_filter_add_sum_filter_not s (fun k => f (p k) = c)]
    have : ∑ k ∈ s.filter (fun k => ¬ f (p k) = c), w k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [Finset.mem_filter] at hk; exact hzero k hk.1 (lt_of_le_of_ne (hle k) hk.2)
    rw [this, add_zero]
  rw [affineCombination_eq_centerMass ht1]
  exact Finset.centerMass_mem_convexHull t (fun k hk => hw0 k (Finset.mem_filter.1 hk).1) (by rw [ht1]; norm_num)
    (fun k hk => ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩)
