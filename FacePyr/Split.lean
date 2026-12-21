/-
Splitting the tiles of a tiling into convex pieces; similar copies of convex polytopes. General tools.

* `ofSplit`: if a locally finite family of sets covers space with pairwise disjoint interiors, and each set is the
  union of finitely many convex polytopes with interior points and pairwise disjoint interiors, then all these pieces
  together form a `ConvexTiling` (not necessarily face to face).
* `splitTiling`: the same for the tiles of a `ConvexTiling`.
* `split_image`: the image of a split under a homeomorphism is a split of the image; `simHomeo g c` is the
  homeomorphism `x ↦ g (c • x)` of a similar copy.
* `image_image_smul`, `similar_trans`: a similar copy of a similar copy is a similar copy (the scale multiplies).
* `similar_isPoly`, `similar_interior`: a similar copy of a convex polytope (with interior points) is one;
  `image_similar_sol` writes `g '' (c • sol a b)` as a solution set.
* `mem_similar`, `lt_of_mem_interior_similar`: membership in `g '' (c • S)` read through `c⁻¹ • g.symm x`.
* `mem_image_invol`, `image_sol_lin`: images under a linear isometry.
* `mkTiling`, `lt_of_mem_interior_sol`, `interior_sol_nonempty`, `negT`, `image_constVAdd`, `image_negT`,
  `int_eq_of`, `int_near`: from DICTO's entry PALOMAR-2026-11-26-000029 (`PlatonicFill/Positive.lean`); unchanged
  except that `lt_of_mem_interior_sol` is stated for every real inner product space.
With Claude (Anthropic). No `sorry`.
-/
module

public import Packets.Lemma2
public import Packets.Pieces

@[expose] public section

open Set Module Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace FacePyr

open Packets
open DehnCanon.Library (R3 sol IsPoly)

/-! ### Splitting the cells of a cover -/

section Split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Splitting the cells of a cover into convex pieces gives a tiling.** The cells `P i` cover space, have pairwise
disjoint interiors and are locally finite; each cell is the union of finitely many convex polytopes `Q i j` with
interior points and pairwise disjoint interiors. Then the pieces `Q i j`, over all `i` and `j`, tile space. -/
def ofSplit {ι : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)] (P : ι → Set E) (hcov : ∀ x, ∃ i, x ∈ P i)
    (hdisj : Pairwise fun i j => Disjoint (interior (P i)) (interior (P j))) (hlf : LocallyFinite P)
    (Q : ∀ i, κ i → Set E) (hpoly : ∀ i j, IsPoly (Q i j)) (hint : ∀ i j, (interior (Q i j)).Nonempty)
    (hunion : ∀ i, P i = ⋃ j, Q i j)
    (hdisjQ : ∀ i, Pairwise fun j j' => Disjoint (interior (Q i j)) (interior (Q i j'))) :
    ConvexTiling (Σ i, κ i) E where
  P p := Q p.1 p.2
  poly p := hpoly p.1 p.2
  nonempty_interior p := hint p.1 p.2
  cover x := by
    obtain ⟨i, hi⟩ := hcov x
    rw [hunion i, mem_iUnion] at hi
    obtain ⟨j, hj⟩ := hi
    exact ⟨⟨i, j⟩, hj⟩
  disjoint := by
    have hsub : ∀ i j, Q i j ⊆ P i := fun i j => by rw [hunion i]; exact subset_iUnion (Q i) j
    rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    show Disjoint (interior (Q i j)) (interior (Q i' j'))
    by_cases hii : i = i'
    · subst hii
      exact hdisjQ i fun hjj => hne (by rw [hjj])
    · exact (hdisj hii).mono (interior_mono (hsub i j)) (interior_mono (hsub i' j'))
  locallyFinite x := by
    have hsub : ∀ i j, Q i j ⊆ P i := fun i j => by rw [hunion i]; exact subset_iUnion (Q i) j
    obtain ⟨U, hU, hfin⟩ := hlf x
    refine ⟨U, hU, (hfin.sigma fun i _ => (Set.univ : Set (κ i)).toFinite).subset ?_⟩
    rintro ⟨i, j⟩ ⟨y, hyQ, hyU⟩
    exact ⟨⟨y, hsub i j hyQ, hyU⟩, mem_univ _⟩

/-- **Splitting the tiles of a tiling.** If each tile of a tiling is the union of finitely many convex polytopes with
interior points and pairwise disjoint interiors, these pieces tile space. -/
def splitTiling {ι : Type*} {κ : ι → Type*} [∀ i, Finite (κ i)] (T : ConvexTiling ι E)
    (Q : ∀ i, κ i → Set E) (hpoly : ∀ i j, IsPoly (Q i j)) (hint : ∀ i j, (interior (Q i j)).Nonempty)
    (hunion : ∀ i, T.P i = ⋃ j, Q i j)
    (hdisjQ : ∀ i, Pairwise fun j j' => Disjoint (interior (Q i j)) (interior (Q i j'))) :
    ConvexTiling (Σ i, κ i) E :=
  ofSplit T.P T.cover T.disjoint T.locallyFinite Q hpoly hint hunion hdisjQ

omit [InnerProductSpace ℝ E] in
/-- The image of a split under a homeomorphism is a split of the image. -/
lemma split_image (f : E ≃ₜ E) {K : Set E} {κ : Type*} {R : κ → Set E} (hK : K = ⋃ j, R j)
    (hR : Pairwise fun j j' => Disjoint (interior (R j)) (interior (R j'))) :
    f '' K = ⋃ j, f '' R j ∧ Pairwise fun j j' => Disjoint (interior (f '' R j)) (interior (f '' R j')) := by
  refine ⟨by rw [hK, image_iUnion], fun j j' h => ?_⟩
  dsimp only
  rw [← f.image_interior, ← f.image_interior]
  exact (disjoint_image_iff f.injective).2 (hR h)

/-- A point inside a polytope satisfies every inequality with a nonzero normal strictly. -/
lemma lt_of_mem_interior_sol {m : Type} {N : m → E} {B : m → ℝ} {x : E}
    (hx : x ∈ interior (sol N B)) (k : m) (hN : N k ≠ 0) : ⟪N k, x⟫ < B k := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hw : 0 < ‖N k‖ := norm_pos_iff.2 hN
  have hy : x + (ε / 2 / ‖N k‖) • N k ∈ sol N B := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw.ne']
    linarith)
  have h : ⟪N k, x + (ε / 2 / ‖N k‖) • N k⟫ ≤ B k := hy k
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have : 0 < ε / 2 / ‖N k‖ * ‖N k‖ ^ 2 := by positivity
  linarith

/-- The homeomorphism `x ↦ g (c • x)`. -/
noncomputable def simHomeo (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : c ≠ 0) : E ≃ₜ E :=
  (Homeomorph.smulOfNeZero c hc).trans g.toHomeomorph

lemma simHomeo_apply (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (x : E) : simHomeo g hc x = g (c • x) := rfl

lemma simHomeo_image (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (S : Set E) :
    simHomeo g hc '' S = g '' (c • S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, Set.smul_mem_smul_set hx, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Membership in a similar copy. -/
lemma mem_similar (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : c ≠ 0) (S : Set E) (x : E) :
    x ∈ g '' (c • S) ↔ c⁻¹ • g.symm x ∈ S := by
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    simpa [inv_smul_smul₀ hc] using hs
  · intro h
    exact ⟨c • c⁻¹ • g.symm x, ⟨_, h, rfl⟩, by rw [smul_inv_smul₀ hc]; simp⟩

/-- A point inside a similar copy of a polytope satisfies the inequalities with nonzero normals strictly. -/
lemma lt_of_mem_interior_similar (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : c ≠ 0) {m : Type} {N : m → E} {B : m → ℝ}
    {x : E} (hx : x ∈ interior (g '' (c • sol N B))) (k : m) (hN : N k ≠ 0) :
    ⟪N k, c⁻¹ • g.symm x⟫ < B k := by
  rw [← simHomeo_image g hc, ← Homeomorph.image_interior] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  have : c⁻¹ • g.symm (simHomeo g hc z) = z := by
    rw [simHomeo_apply, AffineIsometryEquiv.symm_apply_apply, inv_smul_smul₀ hc]
  rw [this]
  exact lt_of_mem_interior_sol hz k hN

/-- An affine isometry of a vector space is its linear part plus its value at `0`. -/
lemma affIso_apply (g : E ≃ᵃⁱ[ℝ] E) (v : E) : g v = g.linearIsometryEquiv v + g 0 := by
  have := g.map_vadd 0 v
  simpa using this

/-- **A similar copy of a solution set is a solution set.** -/
lemma image_similar_sol (g : E ≃ᵃⁱ[ℝ] E) {c : ℝ} (hc : 0 < c) {m : Type} (a : m → E) (b : m → ℝ) :
    g '' (c • sol a b) =
      sol (fun i => g.linearIsometryEquiv (a i)) (fun i => c * b i + ⟪g.linearIsometryEquiv (a i), g 0⟫) := by
  ext y
  rw [mem_similar g hc.ne']
  have hy : y = g.linearIsometryEquiv (g.symm y) + g 0 := by rw [← affIso_apply, g.apply_symm_apply]
  constructor
  · intro h i
    have := h i
    rw [inner_smul_right, inv_mul_le_iff₀ hc] at this
    show ⟪g.linearIsometryEquiv (a i), y⟫ ≤ c * b i + ⟪g.linearIsometryEquiv (a i), g 0⟫
    rw [hy, inner_add_right, LinearIsometryEquiv.inner_map_map]
    linarith
  · intro h i
    have := h i
    show ⟪a i, c⁻¹ • g.symm y⟫ ≤ b i
    rw [inner_smul_right, inv_mul_le_iff₀ hc]
    rw [hy, inner_add_right, LinearIsometryEquiv.inner_map_map] at this
    linarith

end Split

/-! ### Similar copies -/

section Similar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A similar copy of a similar copy, with the scales multiplied. -/
lemma image_image_smul (g g' : E ≃ᵃⁱ[ℝ] E) (c c' : ℝ) (S : Set E) :
    ∃ G : E ≃ᵃⁱ[ℝ] E, g '' (c • (g' '' (c' • S))) = G '' ((c * c') • S) := by
  refine ⟨(g'.linearIsometryEquiv.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ E (c • g' 0))).trans g, ?_⟩
  have key : ∀ s : E, c • g' (c' • s) = c • g' 0 + g'.linearIsometryEquiv ((c * c') • s) := by
    intro s
    rw [affIso_apply g' (c' • s)]
    simp only [smul_add, mul_smul, map_smul]
    abel
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(c * c') • s, ⟨s, hs, rfl⟩, ?_⟩
    simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
    rw [← key]
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    refine ⟨c • g' (c' • s), ⟨g' (c' • s), ⟨c' • s, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    simp only [AffineIsometryEquiv.coe_trans, Function.comp_apply,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv, AffineIsometryEquiv.coe_constVAdd, vadd_eq_add]
    rw [← key]

/-- **A similar copy of a similar copy is a similar copy.** -/
lemma similar_trans {Q R S : Set E} (h1 : SimilarCopy Q R) (h2 : SimilarCopy R S) : SimilarCopy Q S := by
  obtain ⟨g, c, hc, rfl⟩ := h1
  obtain ⟨g', c', hc', rfl⟩ := h2
  obtain ⟨G, hG⟩ := image_image_smul g g' c c' S
  exact ⟨G, c * c', mul_pos hc hc', hG⟩

/-- **A similar copy of a convex polytope is a convex polytope.** -/
lemma similar_isPoly {Q S : Set E} (h : SimilarCopy Q S) (hS : IsPoly S) : IsPoly Q := by
  obtain ⟨g, c, hc, rfl⟩ := h
  obtain ⟨hb, ι, hι, a, b, rfl⟩ := hS
  exact ⟨g.isometry.lipschitzWith.isBounded_image (hb.smul₀ c), ι, hι, _, _, image_similar_sol g hc a b⟩

/-- A similar copy of a set with interior points has interior points. -/
lemma similar_interior {Q S : Set E} (h : SimilarCopy Q S) (hS : (interior S).Nonempty) :
    (interior Q).Nonempty := by
  obtain ⟨g, c, hc, rfl⟩ := h
  rw [← simHomeo_image g hc.ne', ← Homeomorph.image_interior]
  exact hS.image _

end Similar

/-! ### Images under linear isometries -/

section Lin

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The image under an involutive linear isometry is the preimage. -/
lemma mem_image_invol (L : E ≃ₗᵢ[ℝ] E) (hL : ∀ x, L (L x) = x) (S : Set E) (x : E) : x ∈ L '' S ↔ L x ∈ S :=
  ⟨by rintro ⟨y, hy, rfl⟩; rwa [hL], fun h => ⟨L x, h, hL x⟩⟩

/-- The image of a solution set under a linear isometry. -/
lemma image_sol_lin (L : E ≃ₗᵢ[ℝ] E) {m : Type} (a : m → E) (b : m → ℝ) :
    L '' sol a b = sol (fun i => L (a i)) b := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    show ⟪L (a i), L x⟫ ≤ b i
    rw [L.inner_map_map]
    exact hx i
  · intro h
    refine ⟨L.symm y, fun i => ?_, L.apply_symm_apply y⟩
    have := h i
    rw [← L.apply_symm_apply y, L.inner_map_map] at this
    exact this

end Lin

/-! ### A tiling from inequalities (DICTO's entry PALOMAR-2026-11-26-000029) -/

/-- A point satisfying every inequality strictly is an interior point. -/
lemma interior_sol_nonempty {m : Type} [Finite m] {N : m → R3} {B : m → ℝ} (z : R3)
    (hz : ∀ k, ⟪N k, z⟫ < B k) : (interior (sol N B)).Nonempty :=
  ⟨z, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset ((isOpen_iInter_of_finite
    fun k => isOpen_lt (by fun_prop : Continuous fun x : R3 => ⟪N k, x⟫) continuous_const).mem_nhds
    (Set.mem_iInter.2 hz)) fun x hx k => (Set.mem_iInter.1 hx k).le)⟩

/-- **A tiling from inequalities.** Tiles `sol N (B i)` (fixed normals), bounded, with a point satisfying the
inequalities strictly, covering space, such that a point satisfying the inequalities of two tiles strictly
determines the tile, and such that near each point (all forms within 1) only finitely many tiles occur. -/
def mkTiling {ι m : Type} [Fintype m] (N : m → R3) (B : ι → m → ℝ) (hN : ∀ k, N k ≠ 0)
    (hbd : ∀ i, Bornology.IsBounded (sol N (B i)))
    (hint : ∀ i, ∃ z, ∀ k, ⟪N k, z⟫ < B i k)
    (hcov : ∀ x, ∃ i, x ∈ sol N (B i))
    (hdisj : ∀ i j x, (∀ k, ⟪N k, x⟫ < B i k) → (∀ k, ⟪N k, x⟫ < B j k) → i = j)
    (hfin : ∀ x, {i | ∃ y ∈ sol N (B i), ∀ k, |⟪N k, y⟫ - ⟪N k, x⟫| < 1}.Finite) :
    ConvexTiling ι R3 where
  P i := sol N (B i)
  poly i := ⟨hbd i, m, inferInstance, N, B i, rfl⟩
  nonempty_interior i := let ⟨z, hz⟩ := hint i; interior_sol_nonempty z hz
  cover := hcov
  disjoint i j hij := Set.disjoint_left.2 fun x hi hj => hij (hdisj i j x
    (fun k => lt_of_mem_interior_sol hi k (hN k)) (fun k => lt_of_mem_interior_sol hj k (hN k)))
  locallyFinite x := by
    refine ⟨⋂ k, {y | |⟪N k, y⟫ - ⟪N k, x⟫| < 1}, (isOpen_iInter_of_finite fun k =>
      isOpen_lt (by fun_prop) continuous_const).mem_nhds (Set.mem_iInter.2 fun k => by simp),
      (hfin x).subset ?_⟩
    rintro i ⟨y, hyP, hyU⟩
    exact ⟨y, hyP, fun k => by have := Set.mem_iInter.1 hyU k; exact this⟩

/-- The rigid motion `y ↦ t − y` (point reflection, then translation). -/
noncomputable def negT (t : R3) : R3 ≃ᵃⁱ[ℝ] R3 :=
  (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ R3 t)

lemma image_constVAdd (t : R3) {c : ℝ} (hc : c ≠ 0) (S : Set R3) :
    (AffineIsometryEquiv.constVAdd ℝ R3 t) '' (c • S) = {x | c⁻¹ • (x - t) ∈ S} := by
  ext x; simp [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_sub, neg_add_eq_sub]

lemma image_negT (t : R3) {c : ℝ} (hc : c ≠ 0) (S : Set R3) :
    negT t '' (c • S) = {x | c⁻¹ • (t - x) ∈ S} := by
  ext x
  simp only [negT, Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨t - x, h, by simp⟩

lemma int_eq_of {a a' : ℤ} {u : ℝ} (h1 : (a : ℝ) < u) (h2 : u < a + 1) (h3 : (a' : ℝ) < u)
    (h4 : u < a' + 1) : a = a' := by
  have h5 : a < a' + 1 := by exact_mod_cast (by linarith : (a : ℝ) < a' + 1)
  have h6 : a' < a + 1 := by exact_mod_cast (by linarith : (a' : ℝ) < a + 1)
  omega

lemma int_near {a : ℤ} {u v : ℝ} (h1 : (a : ℝ) ≤ u) (h2 : u ≤ a + 1) (h3 : u - v < 1) (h4 : -1 < u - v) :
    a ∈ Set.Icc (⌊v⌋ - 2) (⌊v⌋ + 2) := by
  have f1 := Int.floor_le v
  have f2 := Int.lt_floor_add_one v
  constructor
  · have : ((⌊v⌋ - 2 : ℤ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  · have : (a : ℝ) ≤ ((⌊v⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

end FacePyr
