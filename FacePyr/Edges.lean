/-
Aristotle's Pyramid (DICTO, paper #44): the edges of the five face pyramids (Table 1) and of Antonius (Corollary 3),
each with its dihedral angle.

The paper, Table 1: per face pyramid, the number of base edges with their angle (half the solid's dihedral angle) and
the number of side edges with theirs (`360°/q`); Corollary 3: "along Antonius's 6 triangle edges the angle is
π − θ_I/2 ≈ 110.91° ... and along each of its 6 zigzag side edges 108°".

`EdgeAngles N B fi fj θ`: the solid `sol N B` has the edges `k` (an `IsEdgeData` list: the two faces `fi k`, `fj k` of
each edge, with corners; the list is complete and without repetition), and along edge `k` the dihedral angle
`π − ∠(N (fi k), N (fj k))` (outward normals) is `θ k`.

* `table1_edges`: for the five face pyramids (base face `0`) the base edges (those on face `0`) carry `π/4`,
  `arccos(1/3)/2`, `(π − arccos(1/3))/2`, `arccos(−1/√5)/2`, `arccos(−√5/3)/2` and the side edges `2π/3`, `2π/3`,
  `π/2`, `2π/3`, `2π/5`; there are `4, 3, 3, 5, 3` of each.
* `antonius_edges`: `Antonius` is `(1/4) • sol antN antB`, whose 12 edges carry `π − arccos(−√5/3)/2` on the two
  parallel faces `0` and `6` (the triangles of the antiprism, `antonius_antiprism`) and `3π/5` on the others; 6 of
  each, and every face has 3 edges.

With Claude (Anthropic). No `sorry`.
-/
module

public import FacePyr.Angles

@[expose] public section

open Set Module
open scoped RealInnerProductSpace Pointwise

namespace FacePyr

open Packets PacketsGen
open DehnCanon.Library (sol R3 IsEdgeData)
open DictoNesting.Aristotle44 (Antonius)

/-- The solid `sol N B` has exactly the edges `k`, the edge `k` between the faces `fi k` and `fj k` (edge data with
some corners), and its dihedral angle along edge `k` is `θ k`. -/
def EdgeAngles {m e : ℕ} (N : Fin m → R3) (B : Fin m → ℝ) (fi fj : Fin e → Fin m) (θ : Fin e → ℝ) : Prop :=
  (∃ (κ : Type) (p : κ → R3) (vk vl : Fin e → κ), IsEdgeData N B p fi fj vk vl) ∧
    ∀ k, Real.pi - InnerProductGeometry.angle (N (fi k)) (N (fj k)) = θ k

/-- **Table 1, the edges**: in each face pyramid (base face `0`) the base edges carry half the solid's dihedral angle
and the side edges `360°/q`; the cube's pyramid has 4 of each, the tetrahedron's 3, the octahedron's 3, the
dodecahedron's 5, the icosahedron's 3. -/
theorem table1_edges :
    EdgeAngles pyrCN pyrCB pyrCFi pyrCFj (fun k => if pyrCFi k = 0 then Real.pi / 4 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrTN pyrTB pyrTFi pyrTFj
      (fun k => if pyrTFi k = 0 then Real.arccos (1 / 3) / 2 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrON pyrOB pyrOFi pyrOFj
      (fun k => if pyrOFi k = 0 then (Real.pi - Real.arccos (1 / 3)) / 2 else Real.pi / 2) ∧
    EdgeAngles pyrDN pyrDB pyrDFi pyrDFj
      (fun k => if pyrDFi k = 0 then Real.arccos (-1 / √5) / 2 else 2 * Real.pi / 3) ∧
    EdgeAngles pyrIN pyrIB pyrIFi pyrIFj
      (fun k => if pyrIFi k = 0 then Real.arccos (-√5 / 3) / 2 else 2 * Real.pi / 5) ∧
    ((List.finRange 8).filter (pyrCFi · = 0)).length = 4 ∧ ((List.finRange 6).filter (pyrTFi · = 0)).length = 3 ∧
    ((List.finRange 6).filter (pyrOFi · = 0)).length = 3 ∧ ((List.finRange 10).filter (pyrDFi · = 0)).length = 5 ∧
    ((List.finRange 6).filter (pyrIFi · = 0)).length = 3 := by
  refine ⟨⟨⟨_, pyrCP, pyrCVk, pyrCVl, pyrC_isEdgeData⟩, fun k => ?_⟩,
    ⟨⟨_, pyrTP, pyrTVk, pyrTVl, pyrT_isEdgeData⟩, fun k => ?_⟩,
    ⟨⟨_, pyrOP, pyrOVk, pyrOVl, pyrO_isEdgeData⟩, fun k => ?_⟩,
    ⟨⟨_, pyrDP, pyrDVk, pyrDVl, pyrD_isEdgeData⟩, fun k => ?_⟩,
    ⟨⟨_, pyrIP, pyrIVk, pyrIVl, pyrI_isEdgeData⟩, fun k => ?_⟩, by decide, by decide, by decide, by decide,
    by decide⟩
  · rw [pyrC_val]; fin_cases k <;> simp [pyrCKd, pyrCFi]
  · rw [pyrT_val, arccos_third]; fin_cases k <;> simp [pyrTKd, pyrTFi]
  · rw [pyrO_val, arccos_third]; fin_cases k <;> simp [pyrOKd, pyrOFi] <;> ring
  · rw [pyrD_val, arccos_dod]; fin_cases k <;> simp [pyrDKd, pyrDFi]
  · rw [pyrI_val, arccos_ico]; fin_cases k <;> simp [pyrIKd, pyrIFi] <;> ring

/-- **Antonius's edges** (Corollary 3): `Antonius` is `(1/4) • sol antN antB`, whose 12 edges carry `π − θ_I/2`,
`θ_I = arccos(−√5/3)`, on the two parallel faces `0` and `6` (the triangles of the antiprism) and `3π/5` (108°) on
the zigzag edges between them: 6 triangle edges and 6 zigzag edges, and every face has 3 edges. -/
theorem antonius_edges :
    Antonius = (1 / 4 : ℝ) • sol antN antB ∧
    EdgeAngles antN antB antFi antFj (fun k => if antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6 then
      Real.pi - Real.arccos (-√5 / 3) / 2 else 3 * Real.pi / 5) ∧
    ((List.finRange 12).filter (fun k => antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6)).length = 6 ∧
    ((List.finRange 12).filter (fun k => ¬ (antFi k = 0 ∨ antFi k = 6 ∨ antFj k = 0 ∨ antFj k = 6))).length = 6 ∧
    ∀ f : Fin 8, ((List.finRange 12).filter (fun k => antFi k = f ∨ antFj k = f)).length = 3 := by
  refine ⟨antonius_eq_smul, ⟨⟨_, antP, antVk, antVl, ant_isEdgeData⟩, fun k => ?_⟩, by decide, by decide,
    by decide⟩
  rw [ant_val, arccos_ico]
  fin_cases k <;> simp [antKd, antFi, antFj] <;> ring

end FacePyr
