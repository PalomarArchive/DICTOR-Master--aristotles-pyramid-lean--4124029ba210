/-
Two general facts on solids that agree up to a null set (Haar measure, open sets of positive measure).

* `subset_of_measure_diff`: if a convex set `K` with an interior point lies in a closed set `U` up to a null set,
  then `K ⊆ U`: a point of `K` outside `U` has a ball missing `U`, and the segment to an interior point of `K` gives a
  smaller ball inside `K` and still outside `U`.
* `disjoint_interior_of_null`: two sets meeting in a null set have disjoint interiors.

With these, a decomposition proved up to null sets (finitely many closed pieces in a convex body, pairwise meeting in
null sets, a null remainder) is an exact union with pairwise disjoint interiors.

With Claude (Anthropic). No `sorry`.
-/
module

public import Mathlib

@[expose] public section

open Set MeasureTheory

namespace FacePyr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **A convex body inside a closed set up to a null set lies in it.** -/
lemma subset_of_measure_diff (μ : Measure E) [μ.IsOpenPosMeasure] {K U : Set E} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) (hU : IsClosed U) (h0 : μ (K \ U) = 0) : K ⊆ U := by
  intro x hx
  by_contra hxU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU.isOpen_compl x hxU
  obtain ⟨c, hc⟩ := hint
  have hn := norm_nonneg (c - x)
  have hd : 0 < ‖c - x‖ + r := by positivity
  set t : ℝ := r / (2 * (‖c - x‖ + r)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one (by positivity)]; nlinarith
  have hy := hK.add_smul_sub_mem_interior' (subset_closure hx) hc ⟨ht0, ht1⟩
  have hdist : dist (x + t • (c - x)) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, ht, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith
  have hpos := (isOpen_interior.inter Metric.isOpen_ball).measure_pos μ ⟨_, hy, hdist⟩
  have hsub : interior K ∩ Metric.ball x r ⊆ K \ U := fun z hz => ⟨interior_subset hz.1, hball hz.2⟩
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans h0.le) bot_le)

omit [NormedSpace ℝ E] in
/-- **Sets meeting in a null set have disjoint interiors.** -/
lemma disjoint_interior_of_null (μ : Measure E) [μ.IsOpenPosMeasure] {A B : Set E} (h : μ (A ∩ B) = 0) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hpos := (isOpen_interior.inter isOpen_interior).measure_pos μ (Set.nonempty_iff_ne_empty.2 hne)
  exact hpos.ne' (le_antisymm ((measure_mono (inter_subset_inter interior_subset interior_subset)).trans h.le) bot_le)

end FacePyr
