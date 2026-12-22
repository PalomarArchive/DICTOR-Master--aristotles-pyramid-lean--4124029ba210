/-
Aristotle's Pyramid (DICTO, paper #44), Table 2: an icosahedron and six Admiral Caps make the regular octahedron.

The paper (Table 2): "DICTO's icosahedral octet: an icosahedron + 6 edge roofs (Admiral Caps) is the regular
octahedron"; the icosahedron in the octahedron at the golden section is classical (Pacioli; Fuller's Jitterbug).

The frame is that of `DictoNesting/Vol/Mix057.lean`, before the scaling by `1/2`: the icosahedron `PIco.S` of edge 2
with corners `(0, ±1, ±φ)` and their cyclic permutations, the octahedron `POcta.S`, `|x| + |y| + |z| ≤ φ²`, with
corners `(±φ², 0, 0)`, `(0, ±φ², 0)`, `(0, 0, ±φ²)`, and the twelve tetrahedra `PCapT0.S`, …, `PCapT11.S`; `parts`
lists the icosahedron and the twelve tetrahedra. `Mix057.octa_decomp` shows, by exact volumes, that they lie in the
octahedron, meet pairwise in null sets and leave a null remainder.

* `icosa_golden_section`: every corner `v` of the icosahedron lies on an edge `AB` of the octahedron with
  `φ² v = φ A + B`, so `v − A = (B − A)/φ²` and `v − B = (A − B)/φ`: it divides the edge in the golden ratio
  (Pacioli's position).
* `admiralCap k`: the Admiral Cap at the `k`-th corner of the octahedron (`+z, −z, +x, −x, +y, −y`), the two tetrahedra
  `parts (capIdx k 0)`, `parts (capIdx k 1)` from that corner to the two faces of the icosahedron at the edge it roofs,
  scaled by `1/2` (icosahedron of edge 1); `admiralCap 0` is `Mix057.cap`.
* `admiral_caps`: the octahedron `octaL` is the union of the icosahedron `icosa` and the six Admiral Caps, with pairwise
  disjoint interiors; each Admiral Cap is the image of `Mix057.cap` under a linear isometry (a cyclic permutation of the
  coordinates, with a sign change); and the volume of the octahedron is that of the icosahedron and six caps.

The exact union comes from the null-set decomposition by `FacePyr.subset_of_measure_diff` (a convex body inside a closed
set up to a null set lies in it), the disjoint interiors by `FacePyr.disjoint_interior_of_null`
(`FacePyr/NullFill.lean`).

With Claude (Anthropic). No `sorry`.
-/
module

public import DictoNesting.Vol.Mix057
public import FacePyr.Fill
public import FacePyr.NullFill

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace FacePyr

open DehnCanon.Library (R3 sol)
open DictoHeptahedraProof DictoNesting DictoNesting.Mix057

/-- The two tetrahedra of the `k`-th Admiral Cap in `parts`: `parts (2k + 1)` and `parts (2k + 2)`. -/
def capIdx (k : Fin 6) (h : Fin 2) : Fin 13 := ⟨2 * k.val + 1 + h.val, by omega⟩

/-- **The six Admiral Caps** (DICTO's name): at the corners `+z, −z, +x, −x, +y, −y` of the octahedron `octaL`, the
two tetrahedra from that corner to the two faces of the icosahedron at one of its edges (scaled by `1/2`, icosahedron of
edge 1). -/
noncomputable def admiralCap (k : Fin 6) : Set R3 := (1 / 2 : ℝ) • ⋃ h, parts (capIdx k h)

/-! ### Images of pieces under signed permutations -/

lemma image_piece (g : R3 ≃ₗᵢ[ℝ] R3) (gz : ZV → ZV) (hg : ∀ w, g (toR3 (evV w)) = toR3 (evV (gz w)))
    {n m : ℕ} {t t' : ZV} {A : Fin n → ZV} {B : Fin n → ZP} {A' : Fin m → ZV} {B' : Fin m → ZP}
    (ht : gz t = t') (h1 : ∀ i, ∃ j, gz (A i) = A' j ∧ B i = B' j)
    (h2 : ∀ j, ∃ i, gz (A i) = A' j ∧ B i = B' j) : g '' piece t A B = piece t' A' B' := by
  have key : ∀ (a : ZV) (x : R3),
      ⟪toR3 (evV a), g.symm x - toR3 (evV t)⟫ = ⟪toR3 (evV (gz a)), x - toR3 (evV t')⟫ := by
    intro a x
    rw [← hg, ← ht, ← hg, ← g.inner_map_map, map_sub, g.apply_symm_apply]
  ext x
  have hx : x ∈ g '' piece t A B ↔ g.symm x ∈ piece t A B :=
    ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨g.symm x, h, by simp⟩⟩
  rw [hx, mem_piece_iff, mem_piece_iff]
  constructor
  · intro h j
    obtain ⟨i, hA, hB⟩ := h2 j
    have := h i
    simp only [nR, bR] at this ⊢
    rw [key, hA, hB] at this
    exact this
  · intro h i
    obtain ⟨j, hA, hB⟩ := h1 i
    have := h j
    simp only [nR, bR] at this ⊢
    rw [key, hA, hB]
    exact this

lemma image_half (g : R3 ≃ₗᵢ[ℝ] R3) (S : Set R3) : g '' ((1 / 2 : ℝ) • S) = (1 / 2 : ℝ) • (g '' S) := by
  rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  simp only [map_smul]

lemma disj_half {A B : Set R3} (h : Disjoint (interior A) (interior B)) :
    Disjoint (interior ((1 / 2 : ℝ) • A)) (interior ((1 / 2 : ℝ) • B)) := by
  rw [interior_smul₀ (by norm_num), interior_smul₀ (by norm_num), Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have : b = a := smul_right_injective R3 (by norm_num : (1 / 2 : ℝ) ≠ 0) hab
  exact Set.disjoint_left.1 h ha (this ▸ hb)

lemma piece_closed {n : ℕ} (t : ZV) (A : Fin n → ZV) (B : Fin n → ZP) : IsClosed (piece t A B) := by
  rw [piece, ← Set.image_vadd]
  exact (Homeomorph.addLeft _).isClosedMap _ (sol_closed' _ _)

/-- The cyclic permutation `(x, y, z) ↦ (z, x, y)`. -/
noncomputable def cycL : R3 ≃ₗᵢ[ℝ] R3 := permL (finRotate 3)

lemma cycL_apply (x : R3) : cycL x 0 = x 2 ∧ cycL x 1 = x 0 ∧ cycL x 2 = x 1 := by
  simp only [cycL, permL_apply]
  exact ⟨rfl, rfl, rfl⟩

/-- The isometries taking the cap at `+z` to the caps at `−z, +x, −x, +y, −y`. -/
noncomputable def capIso : Fin 6 → R3 ≃ₗᵢ[ℝ] R3 :=
  ![LinearIsometryEquiv.refl ℝ R3, flipL ![false, false, true], cycL, cycL.trans (flipL ![true, false, false]),
    cycL.trans cycL, (cycL.trans cycL).trans (flipL ![false, true, false])]

/-- The same maps on exact vectors. -/
def capZ : Fin 6 → ZV → ZV :=
  ![id, fun w => (w.1, w.2.1, zpNeg w.2.2), fun w => (w.2.2, w.1, w.2.1), fun w => (zpNeg w.2.2, w.1, w.2.1),
    fun w => (w.2.1, w.2.2, w.1), fun w => (w.2.1, zpNeg w.2.2, w.1)]

lemma capIso_evV (k : Fin 6) (w : ZV) : capIso k (toR3 (evV w)) = toR3 (evV (capZ k w)) := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [capIso, capZ, flipL_apply, cycL_apply, toR3, evV]

/-! ### The theorems -/

/-- **The icosahedron in the octahedron at the golden section** (Pacioli's position): each corner `v` of the icosahedron
`PIco` lies on the edge `AB` of the octahedron `POcta` between two corners `A`, `B` that are neither equal nor opposite,
with `φ² v = φ A + B` (so `v − A = (B − A)/φ²` and `v − B = (A − B)/φ`); the listed corners lie in the solids. -/
theorem icosa_golden_section :
    (∀ k : Fin 12, ∃ i j : Fin 6, i ≠ j ∧ POcta.sP i ≠ zvSmul (-1, 0) (POcta.sP j) ∧
      zvSmul (1, 1) (PIco.sP k) = zvAdd (zvSmul (0, 1) (POcta.sP i)) (POcta.sP j)) ∧
    (∀ k, toR3 (evV (PIco.sP k)) ∈ PIco.S) ∧ (∀ i, toR3 (evV (POcta.sP i)) ∈ POcta.S) := by
  refine ⟨by decide +kernel, fun k => mem_piece_of _ ?_, fun i => mem_piece_of _ ?_⟩
  · revert k; decide +kernel
  · revert i; decide +kernel

lemma octa_union : POcta.S = ⋃ i, parts i := by
  obtain ⟨hsub, -, hnull⟩ := octa_decomp
  refine subset_antisymm ?_ hsub
  have h0 : toR3 (evV POcta.tr) = 0 := by ext i; fin_cases i <;> simp [POcta.tr, evV, ev, toR3]
  refine subset_of_measure_diff volume (piece_convex _ _ _) ?_
    (isClosed_iUnion_of_finite fun i => by fin_cases i <;> exact piece_closed _ _ _) hnull
  rw [POcta.S, piece, h0, zero_vadd]
  refine interior_sol_nonempty 0 fun k => ?_
  simp only [inner_zero_right, bR]
  fin_cases k <;> simp [POcta.sB, ev] <;> linarith [one_lt_gold]

lemma parts_split : (⋃ i, parts i) = parts 0 ∪ ⋃ k, ⋃ h, parts (capIdx k h) := by
  have hc : ∀ i : Fin 13, i ≠ 0 → ∃ k h, capIdx k h = i := by decide
  ext x
  simp only [mem_union, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h0 : i = 0
    · exact Or.inl (h0 ▸ hi)
    · obtain ⟨k, h, rfl⟩ := hc i h0
      exact Or.inr ⟨k, h, hi⟩
  · rintro (h | ⟨k, h, hk⟩)
    · exact ⟨0, h⟩
    · exact ⟨_, hk⟩

lemma cap_pair (k : Fin 6) : (⋃ h, parts (capIdx k h)) = parts (capIdx k 0) ∪ parts (capIdx k 1) := by
  ext x; simp [Fin.exists_fin_two]

/-- The decomposition with the caps as pieces of `parts`. -/
lemma admiral_caps_parts :
    octaL = icosa ∪ ⋃ k, admiralCap k ∧
    (∀ k, Disjoint (interior icosa) (interior (admiralCap k))) ∧
    Pairwise (fun k k' => Disjoint (interior (admiralCap k)) (interior (admiralCap k'))) ∧
    (∀ k, admiralCap k = capIso k '' cap) ∧
    (volume octaL).toReal = (volume icosa).toReal + 6 * (volume cap).toReal := by
  have hpw := parts_pairwise
  have hne : ∀ k h, capIdx k h ≠ 0 := by decide
  have hne' : ∀ k k' h h', k ≠ k' → capIdx k h ≠ capIdx k' h' := by decide
  refine ⟨?_, fun k => ?_, fun k k' hkk => ?_, fun k => ?_, ?_⟩
  · rw [octaL, octa_union, parts_split, Set.smul_set_union, Set.smul_set_iUnion]
    rfl
  · refine disj_half (disjoint_interior_of_null volume ?_)
    rw [Set.inter_iUnion]
    exact measure_iUnion_null fun h => hpw (hne k h).symm
  · refine disj_half (disjoint_interior_of_null volume ?_)
    rw [Set.iUnion_inter]
    refine measure_iUnion_null fun h => ?_
    rw [Set.inter_iUnion]
    exact measure_iUnion_null fun h' => hpw (hne' k k' h h' hkk)
  · rw [admiralCap, cap, image_half, Set.image_union, cap_pair]
    congr 1
    fin_cases k
    · simp [capIdx, parts, capIso]
    all_goals
      first
      | (refine (Set.union_comm _ _).trans (congrArg₂ (· ∪ ·) ?_ ?_) <;>
          exact (image_piece _ _ (capIso_evV _) (by decide) (by decide) (by decide)).symm)
      | (refine congrArg₂ (· ∪ ·) ?_ ?_ <;>
          exact (image_piece _ _ (capIso_evV _) (by decide) (by decide) (by decide)).symm)
  · rw [octaL_volume, icosa_volume, cap_volume, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by linarith [gold_pos])]
    have g2 := gold_sq
    linear_combination ((gold ^ 4 + gold ^ 3 + 2 * gold ^ 2 + 3 * gold + 5) / 6 - 5 / 6) * g2

/-- **Table 2: an icosahedron and six Admiral Caps make the regular octahedron** (DICTO's Admiral Caps; the
icosahedron in the octahedron at the golden section, `icosa_golden_section`). The six Admiral Caps are the images
`capIso k '' cap` of the Admiral Cap `cap` at the corner `(0, 0, φ²/2)` under the identity, the sign change of `z`, the
cyclic permutation `cycL` (`(x, y, z) ↦ (z, x, y)`), it followed by the sign change of `x`, its square, and that followed
by the sign change of `y`: the caps at the corners `+z, −z, +x, −x, +y, −y`. The octahedron `octaL` is the union of the
icosahedron `icosa` and the six caps, with pairwise disjoint interiors, and its volume is the icosahedron's and six
caps'. -/
theorem admiral_caps :
    octaL = icosa ∪ ⋃ k, capIso k '' cap ∧
    (∀ k, Disjoint (interior icosa) (interior (capIso k '' cap))) ∧
    Pairwise (fun k k' => Disjoint (interior (capIso k '' cap)) (interior (capIso k' '' cap))) ∧
    (volume octaL).toReal = (volume icosa).toReal + 6 * (volume cap).toReal := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := admiral_caps_parts
  simp only [← h4]
  exact ⟨h1, h2, h3, h5⟩

end FacePyr
