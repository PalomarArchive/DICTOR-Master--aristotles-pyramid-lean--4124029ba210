/-
Aristotle's Pyramid (DICTO, paper #44), part 3: the main theorem (the "only if" half), Lemma 1, Table 1 read from
the sets, Antonius's angles and Corollary 1.

A set `U` of the five face pyramids (numbered 0 cube, 1 tetrahedron, 2 octahedron, 3 dodecahedron, 4 icosahedron)
fills space (`FillsSpace U`) when there is a tiling of 3-space by convex polytopes (`ConvexTiling`, not necessarily
face to face) each of whose tiles is a similar copy (`SimilarCopy`, reflections allowed, any size) of a pyramid of
`U`, every pyramid of `U` being used.

* `main_theorem_a`, `main_theorem_b`: in every tiling by copies of face pyramids (and, more generally, convex pieces
  whose dihedral angles are rational multiples of π), (a) no tile is a dodecahedron or icosahedron pyramid, and
  (b) tetrahedron pyramids occur if and only if octahedron pyramids do.
* `main_theorem_only_if`: a non-empty set that fills space is `{C}`, `{T, O}` or `{C, T, O}`.
* `corollary1_alone`, `corollary1_pairs`: the "only" halves of Corollary 1.
* `angles_round_an_edge`: Lemma 1 (the edge-angle sum, `lemma2` of the packets development).
* `pyrC_angles` … `pyrI_angles`, `antonius_angles`: Table 1 and Antonius's angles in the paper's notation.
Proofs: the weights (u, v, t) = (3, 0, 0) and (0, −3, 0) exclude the dodecahedron and icosahedron pyramids;
(0, 0, 3) and (0, 0, −3) give (b) (`no_heavy_copy`).
No `sorry`.
-/
module

public import FacePyr.Angles
public import FacePyr.Weights

@[expose] public section

open Set Module

namespace FacePyr

open Packets PacketsGen
open DehnCanon.Library (sol R3 tcone linSpace wedgeAngle)
open DictoNesting.Aristotle44 (Antonius)

/-! ### Table 1 and Antonius in the paper's notation -/

/-- **Table 1, cube pyramid**: its dihedral angles, read from the set, are `π/4` and `2π/3`. -/
theorem pyrC_angles (θ : ℝ) : EdgeAngle pyrCSet θ ↔ θ = Real.pi / 4 ∨ θ = 2 * Real.pi / 3 :=
  pyrC_edgeAngle θ

/-- **Table 1, tetrahedron pyramid**: `arccos (1/3) / 2` and `2π/3`. -/
theorem pyrT_angles (θ : ℝ) : EdgeAngle pyrTSet θ ↔ θ = Real.arccos (1 / 3) / 2 ∨ θ = 2 * Real.pi / 3 := by
  rw [pyrT_edgeAngle, arccos_third, show 2 * γ / 2 = γ by ring]

/-- **Table 1, octahedron pyramid**: `(π − arccos (1/3)) / 2` and `π/2`. -/
theorem pyrO_angles (θ : ℝ) :
    EdgeAngle pyrOSet θ ↔ θ = (Real.pi - Real.arccos (1 / 3)) / 2 ∨ θ = Real.pi / 2 := by
  rw [pyrO_edgeAngle, arccos_third, show (Real.pi - 2 * γ) / 2 = Real.pi / 2 - γ by ring]

/-- **Table 1, dodecahedron pyramid**: `arccos (−1/√5) / 2` and `2π/3`. -/
theorem pyrD_angles (θ : ℝ) : EdgeAngle pyrDSet θ ↔ θ = Real.arccos (-1 / √5) / 2 ∨ θ = 2 * Real.pi / 3 := by
  rw [pyrD_edgeAngle, arccos_dod, show 2 * α / 2 = α by ring]

/-- **Table 1, icosahedron pyramid (the Cleo-Icos)**: `arccos (−√5/3) / 2` and `2π/5`. -/
theorem pyrI_angles (θ : ℝ) : EdgeAngle pyrISet θ ↔ θ = Real.arccos (-√5 / 3) / 2 ∨ θ = 2 * Real.pi / 5 := by
  rw [pyrI_edgeAngle, arccos_ico, show (3 * Real.pi / 2 - 2 * β) / 2 = 3 * Real.pi / 4 - β by ring]

/-- **Antonius's dihedral angles** (Corollary 3): the angles occurring are exactly `π − θ_I/2`, with
`θ_I = arccos (−√5/3)`, and `3π/5` (108°); which edges carry which is `antonius_edges`. -/
theorem antonius_angles (θ : ℝ) :
    EdgeAngle Antonius θ ↔ θ = Real.pi - Real.arccos (-√5 / 3) / 2 ∨ θ = 3 * Real.pi / 5 := by
  rw [antonius_edgeAngle, arccos_ico, show Real.pi - (3 * Real.pi / 2 - 2 * β) / 2 = Real.pi / 4 + β by ring]

/-! ### Lemma 1 -/

/-- **Lemma 1 of the paper (angles round an edge).** In a tiling of 3-space by convex polytopes, at a point `x` of
an edge of a tile (the directions staying in the tile with their opposites span a line), there are finitely many
tiles `J`, containing the tile, with angles `ω j` adding up to `2π`, where the tile's own angle is its wedge angle
at `x` and each other angle is a dihedral angle of that tile (its wedge angle at a point of an edge), `π` (a tile
with `x` inside a face) or `2π`. -/
theorem angles_round_an_edge {ι : Type*} (T : ConvexTiling ι R3) {i : ι} {x : R3} (hx : x ∈ T.P i)
    (h1 : finrank ℝ (linSpace (tcone (T.P i) x)) = 1) :
    ∃ (J : Finset ι) (ω : ι → ℝ), i ∈ J ∧
      ω i = wedgeAngle (tcone (T.P i) x) (linSpace (tcone (T.P i) x)) ∧
      (∀ j ∈ J, (∃ y ∈ T.P j, finrank ℝ (linSpace (tcone (T.P j) y)) = 1 ∧
          ω j = wedgeAngle (tcone (T.P j) y) (linSpace (tcone (T.P j) y))) ∨
        ω j = Real.pi ∨ ω j = 2 * Real.pi) ∧
      ∑ j ∈ J, ω j = 2 * Real.pi :=
  lemma2 T hx h1

/-! ### The five face pyramids and filling space -/

/-- The five face pyramids: 0 cube, 1 tetrahedron, 2 octahedron, 3 dodecahedron, 4 icosahedron (the Cleo-Icos). -/
def facePyr : Fin 5 → Set R3 := ![pyrCSet, pyrTSet, pyrOSet, pyrDSet, pyrISet]

/-- A set `U` of face pyramids fills space: some tiling of 3-space by convex polytopes has every tile a similar
copy of a pyramid of `U`, and uses every pyramid of `U`. -/
def FillsSpace (U : Finset (Fin 5)) : Prop :=
  ∃ (ι : Type) (T : ConvexTiling ι R3), (∀ i, ∃ k ∈ U, SimilarCopy (T.P i) (facePyr k)) ∧
    ∀ k ∈ U, ∃ i, SimilarCopy (T.P i) (facePyr k)

/-- The angles of the five pyramids as coordinates `(q, a, b, c)` of `q·π + a·α + b·β + c·γ`. -/
def coList : Fin 5 → List Co :=
  ![[⟨1 / 4, 0, 0, 0⟩, ⟨2 / 3, 0, 0, 0⟩], [⟨0, 0, 0, 1⟩, ⟨2 / 3, 0, 0, 0⟩], [⟨1 / 2, 0, 0, -1⟩, ⟨1 / 2, 0, 0, 0⟩],
    [⟨0, 1, 0, 0⟩, ⟨2 / 3, 0, 0, 0⟩], [⟨3 / 4, 0, -1, 0⟩, ⟨2 / 5, 0, 0, 0⟩]]

lemma two_mem {θ a b : ℝ} {x y : Co} (ha : x.val = a) (hb : y.val = b) :
    (θ = a ∨ θ = b) ↔ θ ∈ [x, y].map Co.val := by
  simp [ha, hb]

lemma facePyr_co (k : Fin 5) (θ : ℝ) : EdgeAngle (facePyr k) θ ↔ θ ∈ (coList k).map Co.val := by
  fin_cases k
  · show EdgeAngle pyrCSet θ ↔ θ ∈ [(⟨1 / 4, 0, 0, 0⟩ : Co), ⟨2 / 3, 0, 0, 0⟩].map Co.val
    rw [pyrC_edgeAngle]
    exact two_mem (by simp [Co.val]; try ring) (by simp [Co.val]; try ring)
  · show EdgeAngle pyrTSet θ ↔ θ ∈ [(⟨0, 0, 0, 1⟩ : Co), ⟨2 / 3, 0, 0, 0⟩].map Co.val
    rw [pyrT_edgeAngle]
    exact two_mem (by simp [Co.val]) (by simp [Co.val]; try ring)
  · show EdgeAngle pyrOSet θ ↔ θ ∈ [(⟨1 / 2, 0, 0, -1⟩ : Co), ⟨1 / 2, 0, 0, 0⟩].map Co.val
    rw [pyrO_edgeAngle]
    exact two_mem (by simp [Co.val]; try ring) (by simp [Co.val]; try ring)
  · show EdgeAngle pyrDSet θ ↔ θ ∈ [(⟨0, 1, 0, 0⟩ : Co), ⟨2 / 3, 0, 0, 0⟩].map Co.val
    rw [pyrD_edgeAngle]
    exact two_mem (by simp [Co.val]) (by simp [Co.val]; try ring)
  · show EdgeAngle pyrISet θ ↔ θ ∈ [(⟨3 / 4, 0, -1, 0⟩ : Co), ⟨2 / 5, 0, 0, 0⟩].map Co.val
    rw [pyrI_edgeAngle]
    exact two_mem (by simp [Co.val]; try ring) (by simp [Co.val]; try ring)

/-- The four weights of the proof, each nonnegative on the angles of the allowed pyramids. -/
lemma w_D : ∀ k, ∀ x ∈ coList k, 0 ≤ wt 3 0 0 x := by
  intro k; fin_cases k <;> intro x hx <;> simp [coList] at hx <;> rcases hx with rfl | rfl <;> norm_num [wt]

lemma w_I : ∀ k, ∀ x ∈ coList k, 0 ≤ wt 0 (-3) 0 x := by
  intro k; fin_cases k <;> intro x hx <;> simp [coList] at hx <;> rcases hx with rfl | rfl <;> norm_num [wt]

lemma w_T : ∀ k, k ≠ 2 → ∀ x ∈ coList k, 0 ≤ wt 0 0 3 x := by
  intro k hk; fin_cases k <;> intro x hx <;> simp [coList] at hx hk <;> rcases hx with rfl | rfl <;> norm_num [wt]

lemma w_O : ∀ k, k ≠ 1 → ∀ x ∈ coList k, 0 ≤ wt 0 0 (-3) x := by
  intro k hk; fin_cases k <;> intro x hx <;> simp [coList] at hx hk <;> rcases hx with rfl | rfl <;> norm_num [wt]

lemma mem_D : (⟨0, 1, 0, 0⟩ : Co) ∈ coList 3 := by simp [coList]
lemma mem_I : (⟨3 / 4, 0, -1, 0⟩ : Co) ∈ coList 4 := by simp [coList]
lemma mem_T : (⟨0, 0, 0, 1⟩ : Co) ∈ coList 1 := by simp [coList]
lemma mem_O : (⟨1 / 2, 0, 0, -1⟩ : Co) ∈ coList 2 := by simp [coList]

/-! ### The main theorem -/

/-- **Main theorem (a).** In every tiling of 3-space by similar copies of the five face pyramids (and convex
pieces whose dihedral angles are rational multiples of π), no tile is a dodecahedron or an icosahedron pyramid. -/
theorem main_theorem_a {ι : Type*} (T : ConvexTiling ι R3)
    (hk : ∀ i, (∃ k, SimilarCopy (T.P i) (facePyr k)) ∨ RationalAngles (T.P i)) (i : ι) :
    ¬ SimilarCopy (T.P i) pyrDSet ∧ ¬ SimilarCopy (T.P i) pyrISet := by
  have hk' : ∀ i, (∃ k, True ∧ SimilarCopy (T.P i) (facePyr k)) ∨ RationalAngles (T.P i) :=
    fun i => (hk i).imp (fun ⟨k, h⟩ => ⟨k, trivial, h⟩) id
  exact ⟨no_heavy_copy facePyr coList facePyr_co _ T hk' (fun k _ => w_D k) mem_D (by norm_num [wt]) i,
    no_heavy_copy facePyr coList facePyr_co _ T hk' (fun k _ => w_I k) mem_I (by norm_num [wt]) i⟩

/-- **Main theorem (b).** In every such tiling, tetrahedron pyramids occur if and only if octahedron pyramids
occur. -/
theorem main_theorem_b {ι : Type*} (T : ConvexTiling ι R3)
    (hk : ∀ i, (∃ k, SimilarCopy (T.P i) (facePyr k)) ∨ RationalAngles (T.P i)) :
    (∃ i, SimilarCopy (T.P i) pyrTSet) ↔ (∃ i, SimilarCopy (T.P i) pyrOSet) := by
  constructor
  · rintro ⟨i, hi⟩
    by_contra hno
    have hk' : ∀ j, (∃ k, k ≠ 2 ∧ SimilarCopy (T.P j) (facePyr k)) ∨ RationalAngles (T.P j) := by
      intro j
      rcases hk j with ⟨k, hc⟩ | h
      · exact Or.inl ⟨k, by rintro rfl; exact hno ⟨j, hc⟩, hc⟩
      · exact Or.inr h
    exact no_heavy_copy facePyr coList facePyr_co _ T hk' w_T mem_T (by norm_num [wt]) i hi
  · rintro ⟨i, hi⟩
    by_contra hno
    have hk' : ∀ j, (∃ k, k ≠ 1 ∧ SimilarCopy (T.P j) (facePyr k)) ∨ RationalAngles (T.P j) := by
      intro j
      rcases hk j with ⟨k, hc⟩ | h
      · exact Or.inl ⟨k, by rintro rfl; exact hno ⟨j, hc⟩, hc⟩
      · exact Or.inr h
    exact no_heavy_copy facePyr coList facePyr_co _ T hk' w_O mem_O (by norm_num [wt]) i hi

lemma fills_excl {U : Finset (Fin 5)} (h : FillsSpace U) {u v t : ℚ}
    (hw : ∀ k, k ∈ U → ∀ x ∈ coList k, 0 ≤ wt u v t x) {m : Fin 5} (hm : m ∈ U) {x : Co} (hx : x ∈ coList m)
    (hbig : 2 < wt u v t x) : False := by
  obtain ⟨ι, T, hcov, hused⟩ := h
  obtain ⟨i, hi⟩ := hused m hm
  exact no_heavy_copy facePyr coList facePyr_co (· ∈ U) T (fun j => Or.inl (hcov j)) hw hx hbig i hi

/-- **Main theorem, "only if".** A non-empty set of the five face pyramids that fills space is `{C}`, `{T, O}` or
`{C, T, O}` (0 cube, 1 tetrahedron, 2 octahedron). -/
theorem main_theorem_only_if (U : Finset (Fin 5)) (hU : U.Nonempty) (h : FillsSpace U) :
    U = {0} ∨ U = {1, 2} ∨ U = {0, 1, 2} := by
  have h3 : 3 ∉ U := fun h3 => fills_excl h (fun k _ => w_D k) h3 mem_D (by norm_num [wt])
  have h4 : 4 ∉ U := fun h4 => fills_excl h (fun k _ => w_I k) h4 mem_I (by norm_num [wt])
  have h12 : 1 ∈ U → 2 ∈ U := fun h1 => by
    by_contra h2
    exact fills_excl h (fun k hk => w_T k (by rintro rfl; exact h2 hk)) h1 mem_T (by norm_num [wt])
  have h21 : 2 ∈ U → 1 ∈ U := fun h2 => by
    by_contra h1
    exact fills_excl h (fun k hk => w_O k (by rintro rfl; exact h1 hk)) h2 mem_O (by norm_num [wt])
  clear h
  revert hU h3 h4 h12 h21
  revert U
  decide

/-- **Corollary 1, alone.** A single face pyramid that fills space alone is the cube's. -/
theorem corollary1_alone (k : Fin 5) (h : FillsSpace {k}) : k = 0 := by
  have h' := main_theorem_only_if {k} (Finset.singleton_nonempty k) h
  clear h
  revert h'
  revert k
  decide

/-- **Corollary 1, pairs.** Two different face pyramids that fill space together are the tetrahedron's and the
octahedron's. -/
theorem corollary1_pairs (k l : Fin 5) (hkl : k ≠ l) (h : FillsSpace {k, l}) :
    ({k, l} : Finset (Fin 5)) = {1, 2} := by
  have h' := main_theorem_only_if {k, l} (Finset.insert_nonempty _ _) h
  clear h
  revert h' hkl
  revert k l
  decide

end FacePyr
