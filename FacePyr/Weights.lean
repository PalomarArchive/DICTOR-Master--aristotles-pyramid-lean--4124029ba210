/-
Aristotle's Pyramid (DICTO, paper #44), part 2: the counting map as a reusable tool (library module, general).

An angle is written `q·π + a·α + b·β + c·γ` with rational coordinates (`Co`, Dehn packets development), and
`π, α, β, γ` are linearly independent over ℚ (`lemma3`). A weight `wt u v t x = q + u·a + v·b + t·c` is then a
ℚ-linear map on angles with `π ↦ 1`; it is the paper's map `h` up to the normalisation `h(π) = 0` (subtracting
`q`). Around an edge point of a tile the angles of the tiles there add up to `2π` (Lemma 1 of the paper, `lemma2`
of the packets development), so when every angle that occurs has weight at least 0, every angle has weight at most
2 (`tiling_wt_le`). `no_heavy_copy` packages this for any family of solids whose dihedral angles are known as
coordinate lists: a solid with an angle of weight above 2 cannot be a tile.

The weight, `ring_wt_le`, `tiling_wt_le`, `RationalAngles` and `light3_of_rational` are copied unchanged from
DICTO's entry platonic-fill-lean (`PlatonicFill/Fill.lean`, Palomar PALOMAR-2026-11-26-000029), there stated for the
whole Platonic solids; `no_heavy_copy` is new here.
No `sorry`.
-/
module

public import Packets.Pieces
public import Packets.Rings

@[expose] public section

open Set Module Real

namespace FacePyr

open Packets
open DehnCanon.Library (R3)

/-- The weight `q + u·a + v·b + t·c` of an angle `q·π + a·α + b·β + c·γ`. -/
def wt (u v t : ℚ) (x : Co) : ℚ := x.q + u * x.a + v * x.b + t * x.c

/-- `θ` has coordinates of nonnegative weight. -/
def Light3 (u v t : ℚ) (θ : ℝ) : Prop := ∃ x : Co, θ = x.val ∧ 0 ≤ wt u v t x

lemma light3_zero {u v t : ℚ} : Light3 u v t 0 := ⟨⟨0, 0, 0, 0⟩, by simp [Co.val], by simp [wt]⟩

lemma Light3.add {u v t : ℚ} {θ φ : ℝ} (h1 : Light3 u v t θ) (h2 : Light3 u v t φ) :
    Light3 u v t (θ + φ) := by
  obtain ⟨x, hx, hx0⟩ := h1
  obtain ⟨y, hy, hy0⟩ := h2
  refine ⟨⟨x.q + y.q, x.a + y.a, x.b + y.b, x.c + y.c⟩, ?_, ?_⟩
  · rw [hx, hy]; simp only [Co.val]; push_cast; ring
  · have : wt u v t ⟨x.q + y.q, x.a + y.a, x.b + y.b, x.c + y.c⟩ = wt u v t x + wt u v t y := by
      simp only [wt]; ring
    rw [this]; linarith

lemma light3_sum {ι : Type*} {u v t : ℚ} (J : Finset ι) (ω : ι → ℝ) (h : ∀ j ∈ J, Light3 u v t (ω j)) :
    Light3 u v t (∑ j ∈ J, ω j) :=
  Finset.sum_induction ω (Light3 u v t) (fun _ _ h1 h2 => h1.add h2) light3_zero h

/-- **The ring bound.** If every angle of a ring adding up to `2π` has coordinates of nonnegative weight, every
angle of the ring has weight at most 2 (`lemma3` makes the coordinates add up exactly). -/
theorem ring_wt_le {ι : Type*} {u v t : ℚ} {J : Finset ι} {ω : ι → ℝ} (hL : ∀ j ∈ J, Light3 u v t (ω j))
    (hsum : ∑ j ∈ J, ω j = 2 * π) {i : ι} (hi : i ∈ J) {x : Co} (hx : ω i = x.val) : wt u v t x ≤ 2 := by
  classical
  obtain ⟨y, hy, hy0⟩ := light3_sum (J.erase i) ω (fun j hj => hL j (Finset.mem_of_mem_erase hj))
  rw [← Finset.add_sum_erase J ω hi, hx, hy] at hsum
  obtain ⟨h1, h2, h3, h4⟩ := lemma3 (x.q + y.q - 2) (x.a + y.a) (x.b + y.b) (x.c + y.c) (by
    simp only [Co.val] at hsum; push_cast; linear_combination hsum)
  have hw : wt u v t x + wt u v t y = (x.q + y.q) + u * (x.a + y.a) + v * (x.b + y.b) + t * (x.c + y.c) := by
    simp only [wt]; ring
  rw [h2, h3, h4] at hw
  linarith

/-- **The ring bound in a tiling** (from Lemma 2 of the packets development, the paper's Lemma 1). -/
theorem tiling_wt_le {ι : Type*} (T : ConvexTiling ι R3) {u v t : ℚ}
    (hg : ∀ j θ, EdgeAngle (T.P j) θ → Light3 u v t θ) {i : ι} {x : Co} (hx : EdgeAngle (T.P i) x.val) :
    wt u v t x ≤ 2 := by
  obtain ⟨p, hp, h1, hθ⟩ := hx
  obtain ⟨J, ω, hiJ, hωi, hcl, hsum⟩ := lemma2 T hp h1
  refine ring_wt_le (fun j hj => ?_) hsum hiJ (hωi.trans hθ)
  rcases hcl j hj with ⟨y, hy, hy1, hωj⟩ | h | h
  · exact hg j _ ⟨y, hy, hy1, hωj.symm⟩
  · rw [h]; exact ⟨⟨1, 0, 0, 0⟩, by simp [Co.val], by simp [wt]⟩
  · rw [h]; exact ⟨⟨2, 0, 0, 0⟩, by simp [Co.val], by simp [wt]⟩

/-- A convex piece whose dihedral angles, read from the set, are nonnegative rational multiples of π. -/
def RationalAngles (P : Set R3) : Prop := ∀ θ, EdgeAngle P θ → ∃ q : ℚ, 0 ≤ q ∧ θ = q * π

lemma light3_of_rational {P : Set R3} (h : RationalAngles P) (u v t : ℚ) :
    ∀ θ, EdgeAngle P θ → Light3 u v t θ := by
  intro θ hθ
  obtain ⟨q, hq, rfl⟩ := h θ hθ
  exact ⟨⟨q, 0, 0, 0⟩, by simp [Co.val], by simpa [wt] using hq⟩

/-- **The heavy-angle exclusion, general form.** Let `S k` be solids whose dihedral angles are exactly the values
of the coordinate lists `L k`. In a tiling of 3-space whose every tile is a similar copy of some `S k` of an allowed
kind (`A k`) or a convex piece with rational angles, if a weight is nonnegative on the angles of every allowed kind,
no tile is a copy of a solid `S m` (allowed or not) that has an angle of weight above 2. -/
theorem no_heavy_copy {κ ι : Type*} (S : κ → Set R3) (L : κ → List Co)
    (hS : ∀ k θ, EdgeAngle (S k) θ ↔ θ ∈ (L k).map Co.val) (A : κ → Prop) (T : ConvexTiling ι R3)
    (hk : ∀ i, (∃ k, A k ∧ SimilarCopy (T.P i) (S k)) ∨ RationalAngles (T.P i)) {u v t : ℚ}
    (hw : ∀ k, A k → ∀ x ∈ L k, 0 ≤ wt u v t x) {m : κ} {x : Co} (hx : x ∈ L m) (hbig : 2 < wt u v t x)
    (i : ι) : ¬ SimilarCopy (T.P i) (S m) := by
  intro hc
  have hg : ∀ j θ, EdgeAngle (T.P j) θ → Light3 u v t θ := by
    intro j θ hθ
    rcases hk j with ⟨k, hAk, hck⟩ | hr
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((hS k θ).1 ((hck.edgeAngle_iff θ).1 hθ))
      exact ⟨y, rfl, hw k hAk y hy⟩
    · exact light3_of_rational hr u v t θ hθ
  have hxi : EdgeAngle (T.P i) x.val :=
    (hc.edgeAngle_iff _).2 ((hS m _).2 (List.mem_map.2 ⟨x, hx, rfl⟩))
  exact absurd (tiling_wt_le T hg hxi) (not_le.2 hbig)

end FacePyr
