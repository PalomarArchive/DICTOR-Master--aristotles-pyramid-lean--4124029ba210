# Aristotle's Pyramid: which face pyramids fill space; the Cleo-Icos, Antonius and the golden rhombohedron (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of the exact results of **DICTO's paper *Aristotle's Pyramid*** (paper #44, Part I of
*The Centre Pyramids: from Plato to Kepler*, Zenodo, version 4, DICTO DOI: 10.5281/zenodo.23930107; concept DOI
10.5281/zenodo.23529497): the **main theorem** (a non-empty set of the five face pyramids of the Platonic solids fills
space if and only if it is `{C}`, `{T, O}` or `{C, T, O}`: in every tiling no tile is a dodecahedron or icosahedron
pyramid, and tetrahedron pyramids occur exactly when octahedron pyramids do; and the three sets do fill space: six cube
pyramids make a cube, the octet of tetrahedra and octahedra cut from their centres, and the octet below a plane with cube
pyramids above it), **Lemma 1** (angles round an edge), **Lemma 2** (π, arccos(1/3), arccos(−1/√5), arccos(−√5/3)
linearly independent over ℚ), **Corollary 1** (alone exactly the cube pyramid fills space; in pairs exactly the
tetrahedron and octahedron pyramids), **Table 1** (all dihedral angles of the five face pyramids, read from the solids), **Corollary 3**
(the three lines from the icosahedron's centre to the corners of a face meet at arccos(1/√5); the planes x + y + z = 1, 2
cut the golden rhombohedron they span into a Cleo-Icos at each sharp corner and Antonius, with disjoint interiors and
volumes 1 + 4 + 1 = 6 in units of the Cleo-Icos; Antonius is a trigonal antiprism with dihedral angles π − θ_I/2 and
108° along its 6 triangle and 6 zigzag edges; the Cleo-Icos and Antonius fill space, two to one), the edges of **Table 1**,
the exact fractions of **Table 2** and its **Admiral Caps** (an icosahedron and six Admiral Caps make the regular
octahedron, the icosahedron at the golden section of the octahedron's edges).

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic), as declared in formalization.yaml.

## The theorems

Exact numbers `a + bφ` (φ the golden ratio, `gold`) are pairs of integers (`ZP`, evaluated by `ev`), exact vectors are
triples of them (`ZV`, `evV`). A solid is `sol a b = {x ∈ ℝ³ | ⟪a i, x⟫ ≤ b i for all i}`, the solution set of its exact
face inequalities; `zcorn P` lists the real corners of exact data `P`; volume is Lebesgue measure on
`R3 = EuclideanSpace ℝ (Fin 3)`.

For the icosahedron with corners `(0, ±1, ±φ)` and their cyclic permutations, and its face `v₁ = (0, 1, φ)`,
`v₂ = (0, −1, φ)`, `v₃ = (φ, 0, 1)`: the **Cleo-Icos** (`Cleo`) is the cone from the centre over that face, the **golden
rhombohedron** (`Rhombo`) is spanned by `v₁, v₂, v₃`, and **Antonius** (`Antonius`) is the rhombohedron less the Cleo-Icos
at its two sharp corners, the solid with the six corners `vᵢ` and `vᵢ + vⱼ`. Each is given by its exact face planes,
each translated to its centroid and scaled (`Cleo` is 1/4, `Rhombo` and `Antonius` 1/2 of an integer frame).
`rhombo_split` places the three in one frame (`rhomboAt0`, `cleoAt0`, `antoniusMid`, `cleoFar`: translations along
`v₁ + v₂ + v₃` and, for the far Cleo-Icos, the point reflection, the sharp corner at the centre). `Cleo` and the
icosahedron pyramid `pyrISet` of the main theorem (another face, at edge 4) are separate placements of the Cleo-Icos;
no Lean statement relates them. The compared theorems (namespace `AristotlesPyramid`):

| Lean | statement |
|---|---|
| `cleo_volume`, `rhombo_volume`, `antonius_volume` | the volumes are `(3 + √5)/6`, `3 + √5` and `2(3 + √5)/3` (auxiliary, for the icosahedron of edge 2; not stated in the paper; the ratios 4 and 6 of Corollary 3 follow) |
| `antonius_eq` | `volume Antonius = 4 * volume Cleo` |
| `rhombo_eq` | `volume Rhombo = 6 * volume Cleo` |
| `rhombo_coords` | `⟪cutN, a v₁ + b v₂ + c v₃⟫ = a + b + c` (so `⟪cutN, x⟫` is `x + y + z` in coordinates along `v₁, v₂, v₃`), and the placed rhombohedron `rhomboAt0` is the set of the points `a v₁ + b v₂ + c v₃` with `0 ≤ a, b, c ≤ 1` |
| `rhombo_split` | the Cleo-Icos `cleoAt0` at the sharp corner `0`, Antonius `antoniusMid` and the reflected Cleo-Icos `cleoFar` at the far sharp corner are the parts of `rhomboAt0` with `x + y + z ≤ 1`, `1 ≤ x + y + z ≤ 2` and `2 ≤ x + y + z`; their union is `rhomboAt0` and their interiors are pairwise disjoint |
| `FacePyramids.I_goldenAngle` | the lines from the centre to the corners `iP`, `iQ`, `iQ'` (`2v₁, 2v₂, 2v₃`) meet pairwise at `arccos(1/√5)`, the angle of the golden rhombus |
| `antonius_antiprism` | Antonius's solid is the convex hull of its six listed corners, which are exactly its extreme points; each of its 8 face planes passes through exactly 3 corners and each corner lies on exactly 4 faces; faces 0 and 6 (corners 0, 1, 2 and 3, 4, 5) lie in parallel planes either side of the centre; the point reflection in the centre permutes the corners; `R2 / 2` is orthogonal (`R2 R2ᵀ = 4 I`), permutes the corners, keeps each of the two triangles and moves every corner (a three-fold axis) |
| `FacePyramids.C_baseDihedral`, `C_sideDihedral` | cube's face pyramid: `π/4` along a base edge, `2π/3` along a side edge |
| `FacePyramids.T_baseDihedral`, `T_sideDihedral` | tetrahedron's: `arccos(1/3)/2`, `2π/3` |
| `FacePyramids.O_baseDihedral`, `O_sideDihedral` | octahedron's: `(π − arccos(1/3))/2`, `π/2` |
| `FacePyramids.D_baseDihedral`, `D_sideDihedral`, `D_face` | dodecahedron's: `arccos(−1/√5)/2`, `2π/3`; the base corners used are equidistant from the centre with equal sides |
| `FacePyramids.I_baseDihedral`, `I_sideDihedral`, `I_face` | icosahedron's (the Cleo-Icos): `arccos(−√5/3)/2`, `2π/5`; the base is an equilateral triangle with corners equidistant from the centre |
| `icosa_octet_density` | in DICTO's icosahedral octet (one icosahedron of edge 1 per octahedron of edge `φ²/√2`, one of edge 1/2 per tetrahedron of that edge, a tetrahedron counted as four face pyramids `Q′`), the icosahedra take `(175 − 75√5)/12` of the octet cell |
| `dodeca_cube_roofs`, `dogstar_cube_roofs` | the dodecahedron of edge 1 has the volume of the cube of edge `φ` and six of Euclid's roofs; the Dogstar, the cube less its six roofs pointing in |
| `dodeca_dogstar_density` | one dodecahedron of edge 1 per two cubes of edge `φ` takes `(5 + √5)/8` |
| `angles_independent` | Lemma 2: `π`, `arccos(1/3)`, `arccos(−1/√5)`, `arccos(−√5/3)` are linearly independent over ℚ |
| `pyrC_angles`, `pyrT_angles`, `pyrO_angles`, `pyrD_angles`, `pyrI_angles` | Table 1 read from the solids: the dihedral angles of the face pyramid `pyrCSet` (cube) are exactly `π/4` and `2π/3`; of `pyrTSet` `arccos(1/3)/2` and `2π/3`; of `pyrOSet` `(π − arccos(1/3))/2` and `π/2`; of `pyrDSet` `arccos(−1/√5)/2` and `2π/3`; of `pyrISet` (the Cleo-Icos) `arccos(−√5/3)/2` and `2π/5` |
| `antonius_angles` | Antonius's dihedral angles are exactly `π − arccos(−√5/3)/2` (≈ 110.91°) and `3π/5` (108°) (the set of values; which edges carry which: `antonius_edges`) |
| `angles_round_an_edge` | Lemma 1: in a tiling of ℝ³ by convex polytopes, at a point of an edge of a tile, finitely many tiles (the tile among them) have angles adding up to `2π`, each a dihedral angle of its tile, `π` or `2π` |
| `main_theorem_a` | main theorem (a): in every tiling of ℝ³ by similar copies of the five face pyramids (and convex pieces whose dihedral angles are rational multiples of π), no tile is a dodecahedron or icosahedron pyramid |
| `main_theorem_b` | main theorem (b): in every such tiling, tetrahedron pyramids occur if and only if octahedron pyramids occur |
| `main_theorem_only_if` | a non-empty set `U` of the five face pyramids with `FillsSpace U` is `{C}`, `{T, O}` or `{C, T, O}` |
| `corollary1_alone`, `corollary1_pairs` | a face pyramid that fills space alone is the cube's; two different face pyramids that fill space together are the tetrahedron's and the octahedron's |
| `fills_C` | `{C}` fills space: a tiling of ℝ³ whose tiles are all congruent copies of `(1/2) • pyrCSet` (six cube pyramids in each unit cube) |
| `fills_TO` | `{T, O}` fills space: a tiling whose tiles are congruent copies of `(1/2) • pyrTSet` and `pyrOSet` (edge √2), both used (the octet cut from its centres) |
| `fills_CTO` | `{C, T, O}` fills space: a tiling by congruent copies of `(1/2) • pyrCSet`, `(1/2) • pyrTSet` and `pyrOSet`, all three used (the octet below the plane `z = 0`, unit cubes cut into cube pyramids above it) |
| `main_theorem` | **main theorem**: a non-empty set `U` of the five face pyramids satisfies `FillsSpace U` if and only if `U` is `{C}`, `{T, O}` or `{C, T, O}` |
| `cleo_antonius_fill` | the Cleo-Icos and Antonius fill space, two to one: a tiling of ℝ³ by convex polytopes whose tiles, three for each `n ∈ ℤ³`, are translates of `Cleo`, `Antonius` and the point reflection `-Cleo` |
| `table1_edges` | Table 1's edges: in each face pyramid (base face 0) the edges on the base carry half the solid's dihedral angle and the side edges `360°/q` (`EdgeAngles`: exact edge data, `IsEdgeData`, and the angle `π − ∠` of the outward normals along each edge); 4, 3, 3, 5, 3 base edges and as many side edges |
| `antonius_edges` | `Antonius = (1/4) • sol antN antB`; its 12 edges carry `π − arccos(−√5/3)/2` on the two parallel faces 0 and 6 (the triangles; 6 edges) and `3π/5` on the other 6 (zigzag); every face has 3 edges |
| `icosa_golden_section` | each corner `v` of the icosahedron `PIco` (edge 2) lies on an edge `AB` of the octahedron `POcta` (`|x| + |y| + |z| ≤ φ²`) with `φ² v = φ A + B`: the golden section; the listed corners lie in the solids |
| `admiral_caps` | an icosahedron and six Admiral Caps make the regular octahedron: `octaL` is the union of `icosa` (edge 1) and the six images `capIso k '' cap` of the Admiral Cap `cap` under coordinate isometries, with pairwise disjoint interiors, and `vol octaL = vol icosa + 6 vol cap` |
| `corollary1_alone_iff`, `corollary1_pairs_iff` | **Corollary 1**: a face pyramid fills space alone if and only if it is the cube's; two different face pyramids fill space together if and only if they are the tetrahedron's and the octahedron's |

Tilings and angles are those of DICTO's Dehn Canon and Dehn packets developments. A convex polytope (`IsPoly`) is a
bounded intersection of finitely many closed half-spaces; a tiling (`ConvexTiling`) covers ℝ³ with convex polytopes
that have interior points and pairwise disjoint interiors, finitely many near each point, not necessarily face to face.
A similar copy (`SimilarCopy`) is the image of a positive scaling under a rigid motion, reflections allowed. A dihedral
angle is read from the set (`EdgeAngle`): at an edge point, 2π times the share of a small disc across the edge that
lies in the solid. The five face pyramids `facePyr k` (0 cube, 1 tetrahedron, 2 octahedron, 3 dodecahedron, 4
icosahedron) are solution sets with the apex at the centre and one face as base; `FillsSpace U` says that some tiling
has every tile a similar copy of a pyramid of `U` and uses every pyramid of `U`. `FillsSpaceAt U c` asks more: every tile is a congruent copy (the image under a rigid
motion, reflections allowed) of `c k • facePyr k` for some `k ∈ U`, one size for each kind; the three tilings are
stated in this form, with the sizes `c = (1/2, 1/2, 1, ·, ·)`, and `main_theorem` uses `FillsSpace`.

In `FacePyramids`, `dihedral P Q R S` is the angle along the line `PQ` between the half-planes through `R` and `S`
(computed from the parts of `R − P` and `S − P` perpendicular to `Q − P`); each pyramid has its apex at the centre `0`
and one exact base face. `Rec078/Pyramids.lean` was written for DICTO's paper #77 (*Face to Face*), whose Table 1 has
the same angles; of it only the dihedral theorems and `D_face`, `I_face` are compared here.

## Correspondence with the paper

| Paper #44 | Lean (`Challenge.lean`, namespace `AristotlesPyramid`) |
|---|---|
| Corollary 3: the lines from the centre to the corners of a face meet at `arccos(1/√5)`; the planes `x + y + z = 1, 2` cut the prolate golden rhombohedron into a Cleo-Icos at each sharp corner and Antonius, a trigonal antiprism of exactly 4 times the Cleo-Icos's volume (the rhombohedron is 6 times) | `FacePyramids.I_goldenAngle`, `rhombo_coords`, `rhombo_split`, `antonius_eq`, `rhombo_eq`, `antonius_antiprism` (with the auxiliary volumes `cleo_volume`, `rhombo_volume`, `antonius_volume`) |
| Table 1: the dihedral angles of the five face pyramids along base and side edges | the ten `FacePyramids.*_baseDihedral`, `*_sideDihedral`, with `D_face`, `I_face` |
| Table 2: the icosahedra take `(175 − 75√5)/12` in the icosahedral octet (F21) | `icosa_octet_density` |
| Table 2 and §5: the dodecahedron is a cube with six of Euclid's roofs, the Dogstar the cube less six roofs (by volume); the dodecahedra take `(5 + √5)/8` | `dodeca_cube_roofs`, `dogstar_cube_roofs`, `dodeca_dogstar_density` |
| Main theorem, "only if" ((a) no D or I tile; (b) T tiles if and only if O tiles; so `{C}`, `{T, O}` or `{C, T, O}`) | `main_theorem_a`, `main_theorem_b`, `main_theorem_only_if` |
| Main theorem, "if" ("The three sets fill space": six cube pyramids make a cube; the octet cut from its centres; the octet below `z = 0`, cube pyramids above) | `fills_C`, `fills_TO`, `fills_CTO` |
| Main theorem (the equivalence) | `main_theorem` |
| Lemma 1 (angles round an edge) | `angles_round_an_edge` |
| Lemma 2 (π, α, θ_D, θ_I linearly independent over ℚ) | `angles_independent` |
| Table 1, every angle of each pyramid, read from the solid | `pyrC_angles`, `pyrT_angles`, `pyrO_angles`, `pyrD_angles`, `pyrI_angles` |
| Corollary 1, "only" halves (alone only C; in pairs only T with O) | `corollary1_alone`, `corollary1_pairs` |
| Corollary 1 (both halves, as equivalences) | `corollary1_alone_iff`, `corollary1_pairs_iff` |
| Corollary 3: Antonius's angles `π − θ_I/2` and 108° | `antonius_angles` |
| Corollary 3: `π − θ_I/2` along Antonius's 6 triangle edges, 108° along its 6 zigzag edges | `antonius_edges` |
| Corollary 3: Cleo-Icos and Antonius fill space, two to one | `cleo_antonius_fill` |
| Table 1: the numbers of base and side edges of each face pyramid, with their angles | `table1_edges` |
| Table 2: an icosahedron + 6 edge roofs (Admiral Caps) is the regular octahedron; the icosahedron in the octahedron at the golden section | `admiral_caps`, `icosa_golden_section` |

Not formalised: **Corollary 2** (equal numbers of T and O pyramids: an integral of the counting map along all edges
inside a ball, with the tiles meeting the sphere counted by a packing bound; neither the edge-length integral over a
tiling nor the packing bound is in the library or in Mathlib's tiling-free setting, and they are a development of their
own); the **counting-map remark** of Corollary 3 (edges weighted by length: the angles along each edge are now proved,
but the lengths need the corners, which `EdgeAngles` keeps existential; stating them would put the corner data of the
generated solids into `Challenge.lean`, already at 982 of its 1,000 lines); and that the **icosahedral octet** and the
**dodecahedra with Dogstars** tile space (Table 2): the octet's octahedra are now the icosahedron and six Admiral Caps
(`admiral_caps`), but the icosahedra of edge 1/2 "with corner and edge caps" in the tetrahedra have no exact
decomposition in the library (only the volume count of `icosa_octet_density`), and the Dogstar is not convex
(`dogstar_not_convex` in the library), so the convex tilings used here do not apply; both would also need new
definitions beyond the Challenge's line limit. Those tilings enter only through volume ratios with the counts per cell
written into the statements. That the exact data are the named solids is shown only as far as the statements go (the antiprism
structure, `D_face`, `I_face`, the dihedral angles and edges, the golden section). The definition `FillsSpace` allows any sizes and any number
of sizes, where the paper fixes finitely many sizes; for the "only if" half this makes the Lean statement stronger,
and the "if" half is proved in the paper's form, one size for each kind (`FillsSpaceAt`).
These limits are stated in `formalization.yaml` (`status`, `fidelity`) and in `CLAIMS.md`.

## Proof account

Each solid is given by its exact face planes in ℤ[φ] (scaled to integers). Its volume comes from a fan certificate
(`DictoNesting/VolZ.lean`, `ZFan`): for each face, its corners in cyclic order, each edge's neighbouring face and
multiplicity, every condition (corners on their faces and inside the solid, positive triangles, consistent edges)
decided by the kernel (`decide +kernel`); the fan of tetrahedra from the centre then fills the solid up to a null set,
and the determinants sum to `T`, so the volume is `T / 6`. The ratios 4 and 6 follow in ℝ. The antiprism: `ant_in` and
`ant_sum` (kernel-decided) give `sol = convexHull` of the corners and its extreme points (`DictoNesting/Extreme.lean`);
the incidences, the symmetry and the rotation are decisions on ℤ[φ] data. Table 1 (`Rec078/Pyramids.lean`): the three
dot products of each angle are computed exactly and the arccos identified through `cos(2π/3)`, `cos(2π/5)` and the
half-angle formula. Table 2 (`Grp51/R052.lean`): the volumes of `DictoNesting/Vol/Mix057.lean` (each by its own fan
certificate), combined by `linear_combination` with `φ² = φ + 1`. The cut of the rhombohedron
(`FacePyr/RhomboSplit.lean`): every point is `a v₁ + b v₂ + c v₃` (`bv_surj`), and each placed solid's face
inequalities become, with `φ² = φ + 1` (`nlinarith`), bounds on `a, b, c` and `a + b + c` (`mem_rhomboAt0`,
`mem_cleoAt0`, `mem_antoniusMid`, `mem_cleoFar`); the interiors are disjoint since a point inside satisfies the cutting
inequality strictly (`lt_of_mem_interior_sol`). The golden rhombus angle from `I_face` and the dot products, as `I_apexCos`.

The tiling by Cleo-Icos and Antonius (`FacePyr/GoldenTiling.lean`): the coordinates along `v₁, v₂, v₃` are linear forms
(`coA`, `coB`, `coC`), so the golden rhombohedra `bv n₁ n₂ n₃ + rhomboAt0` (`n ∈ ℤ³`) are a tiling from inequalities
(`mkTiling`, as for the unit cubes); each is cut by `rhombo_split`, translated (`split_image`), and `splitTiling` gives
the tiling. The edges (`FacePyr/Edges.lean`): the kernel-checked edge data of the generated solids (`*_isEdgeData`)
and the angle at each edge from its kind (`*_val`), with the edge counts decided. The Admiral Caps
(`FacePyr/AdmiralCaps.lean`): the library proves, by exact volumes, that the icosahedron and the twelve tetrahedra
of the six caps lie in the octahedron, meet pairwise in null sets and leave a null remainder (`octa_decomp`); two
general lemmas (`FacePyr/NullFill.lean`) turn this into an exact union (a convex body inside a closed set up to a null
set lies in it) with disjoint interiors (sets meeting in a null set have disjoint interiors). Each cap is the image of
the cap at `+z` under a signed cyclic permutation of the coordinates, checked on the exact face data (`image_piece`,
by `decide`); the golden section is a decision on ℤ[φ] corners.

The main theorem follows the paper's counting map. Every dihedral angle of the five pyramids and of Antonius is
`q·π + a·α + b·β + c·γ` with rational coordinates, where `α = arctan φ`, `β = arccos(1/√6)`, `γ = arccos √(2/3)`
(`θ_D = 2α`, `θ_I = 3π/2 − 2β`, `arccos(1/3) = 2γ`), and `π, α, β, γ` are linearly independent over ℚ (`lemma3` of the
Dehn packets development, by Niven's theorem, Mathlib `niven`, and a field argument; the paper uses the Splitting
Theorem of Conway, Radin and Sadun instead). Lemma 2 follows by a change of basis. The angles of each solid are read
from the set by `edgeAngle_edgeData` (the angles between the face normals at the edges), with exact edge data generated
by `scripts/gen/gen_pieces.py` and rechecked by the kernel (`FacePyr/GenPyrC.lean`, `GenPyrT.lean`, `GenPyrO.lean`,
`GenAnt.lean`; `Packets/GenPyrD.lean`, `GenPyrI.lean`). A weight `q + u·a + v·b + t·c` is the paper's map `h` (up to
the term in `π`); by Lemma 1 a weight that is nonnegative on every angle occurring bounds every angle by 2
(`FacePyr/Weights.lean`, `no_heavy_copy`). The weights (3, 0, 0) and (0, −3, 0) exclude the dodecahedron and
icosahedron pyramids; (0, 0, 3) and (0, 0, −3) give (b). The finite case analysis over the 31 non-empty sets is decided
by the kernel (`decide`).

The "if" half follows the paper's constructions. A general lemma (`FacePyr/Split.lean`, `ofSplit`, `splitTiling`): if
the cells of a locally finite cover with disjoint interiors (for instance the tiles of a tiling) are each the union of
finitely many convex polytopes with interior points and disjoint interiors, these pieces tile space; with it, similar
copies of similar copies are similar copies (`similar_trans`) and similar copies of convex polytopes are convex
polytopes (`similar_isPoly`). In the cube `[−1, 1]³` (`FacePyr/Fill.lean`) the six cube pyramids `refC j` (images of
`pyrCSet` under coordinate permutations and the point reflection) cover the cube with disjoint interiors
(`refC_union`, `refC_disj`: the coordinate of largest absolute value picks the pyramid); so do the regular tetrahedron of
the four corners with an even number of minus signs, cut from its centre into its four face pyramids `refT s` (images of
`pyrTSet` under the rotations by π about the axes), and the four octahedron pyramids `refO s` at the other corners
(images of `(−1, −1, −1) + 2 • pyrOSet`, face pyramids of octahedra centred at those corners) (`refTO_union`: the least
of `x+y+z, x−y−z, −x+y−z, −x−y+z` picks the piece). Each unit cube is `[−1, 1]³` halved and placed by a translation, or by
the point reflection in its centre when `n₁ + n₂ + n₃` is even, so that the octahedron pyramids sit at the integer
corners of odd coordinate sum: the octahedra centred at the points of odd coordinate sum and one tetrahedron in each
unit cube, the octet cut from its centres, as in the paper. `pyrTiling kind` splits the unit-cube tiling (`cubeTiling`,
as in DICTO's entry PALOMAR-2026-11-26-000029) cube by cube: every cube into cube pyramids gives `{C}`, every cube into
tetrahedron and octahedron pyramids gives `{T, O}`, and the cubes with `n₃ ≥ 0` into cube pyramids, the others into
tetrahedron and octahedron pyramids, gives `{C, T, O}`, the paper's half-space construction.

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the 49 statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `DictoNesting/Aristotle44.lean`, `DictoNesting/Vol/A44*.lean` | the Cleo-Icos, the rhombohedron, Antonius: data, fan certificates, volumes |
| `Grp51/R052.lean` | Antonius a trigonal antiprism; the Table 2 ratios |
| `Rec078/Pyramids.lean` | Table 1: the five face pyramids |
| `DictoNesting/Vol/Mix057.lean` | the exact solids of Table 2 and their volumes |
| `DictoNesting/*.lean`, `DehnCanon/*.lean`, `DictoHeptahedra/ZPhi.lean` | ℤ[φ] arithmetic, solution-set solids, convex hulls and extreme points, fan volumes |
| `FacePyr/Main.lean` | the main theorem ("only if"), Corollary 1 ("only"), Lemma 1, Table 1 and Antonius's angles in the paper's notation |
| `FacePyr/Split.lean` | general tools: splitting the tiles of a tiling into convex pieces gives a tiling; similar copies of similar copies and of convex polytopes; the tiling from inequalities |
| `FacePyr/Fill.lean` | the "if" half: the cube cut into six cube pyramids, or into four tetrahedron and four octahedron pyramids; the unit-cube tiling; the three tilings; the main theorem and Corollary 1 as equivalences |
| `FacePyr/RhomboSplit.lean` | Corollary 3 in one frame: the cut of the golden rhombohedron by the planes `x + y + z = 1, 2`; the golden rhombus angle |
| `FacePyr/GoldenTiling.lean` | Corollary 3: the lattice of golden rhombohedra, each cut into two Cleo-Icos and Antonius: they fill space, two to one |
| `FacePyr/Edges.lean` | the edges of the five face pyramids (Table 1) and of Antonius, with their dihedral angles |
| `FacePyr/AdmiralCaps.lean` | Table 2: the icosahedron at the golden section; an icosahedron and six Admiral Caps make the regular octahedron |
| `FacePyr/NullFill.lean` | general tools: a convex body inside a closed set up to a null set lies in it; sets meeting in a null set have disjoint interiors |
| `FacePyr/Angles.lean` | Lemma 2; the dihedral angles of the five face pyramids and of Antonius, read from the sets |
| `FacePyr/Weights.lean` | the counting map as a general tool: the ring bound in a tiling and `no_heavy_copy` |
| `FacePyr/Gen*.lean` | exact edge data of the cube, tetrahedron and octahedron pyramids and of Antonius (generated) |
| `Packets/*.lean`, `DehnCanon/Dehn10Edges.lean` | DICTO's Dehn packets development: tilings, Lemma 1 (`lemma2`), similar copies, set-defined angles, `lemma3`, the dodecahedron and icosahedron pyramids |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |
| `scripts/gen/gen_pieces.py` | writes the exact edge data (exact arithmetic in ℚ(√5), each fact checked before it is written) |

The library modules are those of DICTO's Lean library, unchanged except: `Grp51/R052.lean` and `Rec078/Pyramids.lean`
gain the module header (`module`, `public import`, `@[expose] public section`), `Grp51/R052.lean` imports the three
modules it uses (`DictoNesting.Aristotle44`, `DictoNesting.Vol.Mix057`, `DictoNesting.Extreme`), one note line on
the library's build was removed from its docstring, and the docstring of `D_face` in `Rec078/Pyramids.lean` names what
it proves (four corners, three consecutive sides). `Challenge.lean` copies their definitions and statements character
for character, with the namespaces renamed (`DictoHeptahedraProof`, `DehnCanon.Library`, `DictoNesting`,
`DictoNesting.Aristotle44`, `Grp51.R052`, `Packets`, `PacketsGen`, `FacePyr` → `AristotlesPyramid`; `Rec078` →
`AristotlesPyramid.FacePyramids`; the qualifier `DehnCanon.Library.` dropped). The `Packets` modules and
`DehnCanon/Dehn10Edges.lean` are those of DICTO's entry PALOMAR-2026-11-26-000007 (https://github.com/DICTOR-Master/dehn-packets-lean,
commit `8bdd1e15f66e03959cd05438056da909762c7682`), unchanged except the import paths (`Packets.Canon.` → `DehnCanon.`);
`FacePyr/Weights.lean` copies the weight and ring bound of DICTO's entry PALOMAR-2026-11-26-000029
(`PlatonicFill/Fill.lean`); `FacePyr/Split.lean` copies `mkTiling` and its helpers from the same entry
(`PlatonicFill/Positive.lean`), unchanged except that `lt_of_mem_interior_sol` is stated for every real inner product
space, and `FacePyr/Fill.lean` builds the unit-cube tiling as that entry does.

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The 49 theorems depend only on the axioms `propext`,
`Classical.choice` and `Quot.sound`. Neither `sorry` (outside `Challenge.lean`) nor `native_decide` is used. Every Lean
file uses the module system.

## How to check

```
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bash scripts/verify-comparator.sh
```

`scripts/check-lean-sources.py`, `scripts/verify-comparator.sh` and `scripts/validate-formalization.rb` come from
Palomar's entry template (PalomarRegistry). `verify-comparator.sh` runs `lake comparator` with Lean's kernel and the
toolchain's independent kernels NanoDa and con-ron, as Palomar does (`CON_RON_JOBS=1` runs con-ron with one job, for
smaller machines). The entry is submitted through Palomar's form, https://submit.palomar-registry.org/.

## Credits

The claim examined is Aristotle's (*On the Heavens* III.8, 306b): among solids only "the pyramid and the cube" fill
space; its history is told by J. C. Lagarias and C. Zong (*Mysteries in packing regular tetrahedra*, Notices AMS 59,
2012). The question, the proposal that Aristotle may have meant the Cleo-Icos, and the names Cleo-Icos, Antonius and
Admiral Caps are DICTO's (the name Dogstar too, as given in #42), as are Antonius, the Admiral Caps, the Cleo-Icos and
Antonius filling (#20), the icosahedral octet (Kaleidohedra finding F21) and the exact Sunstar lattice (#42); the
Cleo-Icos solid is classical (credited in #20). The roofs of the dodecahedron are Euclid's (*Elements* XIII.17); the
Dogstar solid (stellation 8) and the dodecahedron–Dogstar tiling are G. W. Hart's (1996). The paper's Lemma 2 uses the Splitting Theorem of J. H. Conway,
C. Radin and L. Sadun (Discrete Comput. Geom. 22, 1999); the Lean proof goes through Niven's theorem (I. Niven,
*Irrational Numbers*, 1956; Mathlib `niven`) instead. Lemma 1 is the edge count behind the theorem that a
polyhedron which tiles space has Dehn invariant zero (H. E. Debrunner, Arch. Math. 35, 1980; J. C. Lagarias and
D. Moews, Discrete Comput. Geom. 13, 1995: the paper's [9] and [10]). DICTO's entry PALOMAR-2026-11-26-000029 v1
(https://github.com/DICTOR-Master/platonic-fill-lean) treats the whole Platonic solids (no regular tetrahedron fills
space alone); this entry takes its weight method (`FacePyr/Weights.lean`) and applies it to the face pyramids, and its
tiling from inequalities and unit-cube tiling (`FacePyr/Split.lean`, `FacePyr/Fill.lean`). The octet of regular
tetrahedra and octahedra is Maurolico's (1529), as Lagarias and Zong recount; cutting it from its centres into face
pyramids, and the half-space construction joining it to the cube pyramids, are the paper's. The tilings, Lemma 1, the set-defined angles, the independence of π, α, β, γ and the dodecahedron and icosahedron pyramids
are from DICTO's entry PALOMAR-2026-11-26-000007 (https://github.com/DICTOR-Master/dehn-packets-lean), whose Lemma 2 is
the Lemma 1 of this paper. The `DehnCanon` modules are from DICTO's entry PALOMAR-2026-11-20-000003
(https://github.com/DICTOR-Master/dehn-canon-lean).

## Papers

- DICTO, *Aristotle's Pyramid* (paper #44), Zenodo, version 4, DICTO DOI: 10.5281/zenodo.23930107 (concept
  10.5281/zenodo.23529497).
- DICTO, *The FUJI Family* (#20), Zenodo, DICTO DOI: 10.5281/zenodo.23357896 (§5.6–5.7).
- DICTO, *The DICTO Sunstar* (#42), Zenodo, DICTO DOI: 10.5281/zenodo.23497702 (Table 2: the exact dodecahedron–Dogstar
  tiling).
- DICTO, *Kaleidohedra by DICTO*, finding F21 "The icosahedral octet", Zenodo, DICTO DOI: 10.5281/zenodo.23284390
  (Table 2).

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
