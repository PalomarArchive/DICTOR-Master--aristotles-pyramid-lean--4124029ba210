# Aristotle's Pyramid: the Cleo-Icos, Antonius and the golden rhombohedron, Tables 1 and 2 (Lean 4 + Mathlib)

A Lean 4 / Mathlib formalisation of the exact results of **DICTO's paper *Aristotle's Pyramid*** (paper #44, Part I of
*The Centre Pyramids: from Plato to Kepler*, Zenodo, version 4, DICTO DOI: 10.5281/zenodo.23930107; concept DOI
10.5281/zenodo.23529497) that are computations on explicit solids: Corollary 3 (the golden rhombohedron is two
Cleo-Icos and Antonius, with volumes 1 + 4 + 1 = 6 in units of the Cleo-Icos, and Antonius is a trigonal antiprism), Table 1 (the dihedral angles of the
five face pyramids) and the exact fractions of Table 2.

Author and maintainer: DICTO. The Lean code was written with Claude (Anthropic), as declared in formalization.yaml.

## The theorems

Exact numbers `a + bφ` (φ the golden ratio, `gold`) are pairs of integers (`ZP`, evaluated by `ev`), exact vectors are
triples of them (`ZV`, `evV`). A solid is `sol a b = {x ∈ ℝ³ | ⟪a i, x⟫ ≤ b i for all i}`, the solution set of its exact
face inequalities; `zcorn P` lists the real corners of exact data `P`; volume is Lebesgue measure on
`R3 = EuclideanSpace ℝ (Fin 3)`.

For the icosahedron with corners `(0, ±1, ±φ)` and their cyclic permutations, and its face `v₁ = (0, 1, φ)`,
`v₂ = (0, −1, φ)`, `v₃ = (φ, 0, 1)`: the **Cleo-Icos** (`Cleo`) is the cone from the centre over that face, the **golden
rhombohedron** (`Rhombo`) is spanned by `v₁, v₂, v₃`, and **Antonius** (`Antonius`) is the rhombohedron less the Cleo-Icos
at its two sharp corners, the solid with the six corners `vᵢ` and `vᵢ + vⱼ`. The compared theorems (namespace
`AristotlesPyramid`):

| Lean | statement |
|---|---|
| `cleo_volume`, `rhombo_volume`, `antonius_volume` | the volumes are `(3 + √5)/6`, `3 + √5` and `2(3 + √5)/3` |
| `antonius_eq` | `volume Antonius = 4 * volume Cleo` |
| `rhombo_eq` | `volume Rhombo = 6 * volume Cleo` |
| `antonius_antiprism` | Antonius's solid is the convex hull of its six listed corners, which are exactly its extreme points; each of its 8 face planes passes through exactly 3 corners and each corner lies on exactly 4 faces; faces 0 and 6 (corners 0, 1, 2 and 3, 4, 5) lie in parallel planes either side of the centre; the point reflection in the centre permutes the corners; `R2 / 2` is orthogonal (`R2 R2ᵀ = 4 I`), permutes the corners, keeps each of the two triangles and moves every corner (a three-fold axis) |
| `FacePyramids.C_baseDihedral`, `C_sideDihedral` | cube's face pyramid: `π/4` along a base edge, `2π/3` along a side edge |
| `FacePyramids.T_baseDihedral`, `T_sideDihedral` | tetrahedron's: `arccos(1/3)/2`, `2π/3` |
| `FacePyramids.O_baseDihedral`, `O_sideDihedral` | octahedron's: `(π − arccos(1/3))/2`, `π/2` |
| `FacePyramids.D_baseDihedral`, `D_sideDihedral`, `D_face` | dodecahedron's: `arccos(−1/√5)/2`, `2π/3`; the base corners used are equidistant from the centre with equal sides |
| `FacePyramids.I_baseDihedral`, `I_sideDihedral`, `I_face` | icosahedron's (the Cleo-Icos): `arccos(−√5/3)/2`, `2π/5`; the base is an equilateral triangle with corners equidistant from the centre |
| `icosa_octet_density` | in DICTO's icosahedral octet (one icosahedron of edge 1 per octahedron of edge `φ²/√2`, one of edge 1/2 per tetrahedron of that edge, a tetrahedron counted as four face pyramids `Q′`), the icosahedra take `(175 − 75√5)/12` of the octet cell |
| `dodeca_cube_roofs`, `dogstar_cube_roofs` | the dodecahedron of edge 1 has the volume of the cube of edge `φ` and six of Euclid's roofs; the Dogstar, the cube less its six roofs pointing in |
| `dodeca_dogstar_density` | one dodecahedron of edge 1 per two cubes of edge `φ` takes `(5 + √5)/8` |

In `FacePyramids`, `dihedral P Q R S` is the angle along the line `PQ` between the half-planes through `R` and `S`
(computed from the parts of `R − P` and `S − P` perpendicular to `Q − P`); each pyramid has its apex at the centre `0`
and one exact base face.

## Correspondence with the paper

| Paper #44 | Lean (`Challenge.lean`, namespace `AristotlesPyramid`) |
|---|---|
| Corollary 3: the planes `x + y + z = 1, 2` cut the prolate golden rhombohedron into a Cleo-Icos at each sharp corner and Antonius, a trigonal antiprism of exactly 4 times the Cleo-Icos's volume (the rhombohedron is 6 times) | `cleo_volume`, `rhombo_volume`, `antonius_volume`, `antonius_eq`, `rhombo_eq`, `antonius_antiprism` |
| Table 1: the dihedral angles of the five face pyramids along base and side edges | the ten `FacePyramids.*_baseDihedral`, `*_sideDihedral`, with `D_face`, `I_face` |
| Table 2: the icosahedra take `(175 − 75√5)/12` in the icosahedral octet (F21) | `icosa_octet_density` |
| Table 2 and §5: the dodecahedron is a cube with six of Euclid's roofs, the Dogstar the cube less six roofs; the dodecahedra take `(5 + √5)/8` | `dodeca_cube_roofs`, `dogstar_cube_roofs`, `dodeca_dogstar_density` |

Not formalised: the **main theorem** (a non-empty set of the five face pyramids fills space if and only if it is
`{C}`, `{T, O}` or `{C, T, O}`), **Lemma 1** (angles round an edge of a tiling add up to 2π), **Lemma 2** (π, α, θ_D,
θ_I linearly independent over ℚ, from the Splitting Theorem of Conway, Radin and Sadun), **Corollaries 1 and 2**, and
of Corollary 3 the angles of Antonius (`π − θ_I/2` along its triangle edges, 108° along its zigzag edges) and the
counting-map remark. No tiling of space is stated: neither the three fillings of the main theorem nor the lattice of
golden rhombohedra, the icosahedral octet or the dodecahedron–Dogstar tiling; Table 2's densities are ratios of
volumes, with the counts per cell written into the statements. That the exact data are the named solids is shown only
as far as the statements go (the antiprism structure, `D_face`, `I_face`). These limits are stated in
`formalization.yaml` (`status`, `fidelity`) and in `CLAIMS.md`.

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
certificate), combined by `linear_combination` with `φ² = φ + 1`.

## Files

| file | content |
|---|---|
| `Challenge.lean` | the definitions and the 22 statements, every proof `sorry`; imports only Mathlib |
| `Solution.lean` | the same text, each proof taken from the library |
| `DictoNesting/Aristotle44.lean`, `DictoNesting/Vol/A44*.lean` | the Cleo-Icos, the rhombohedron, Antonius: data, fan certificates, volumes |
| `Grp51/R052.lean` | Antonius a trigonal antiprism; the Table 2 ratios |
| `Rec078/Pyramids.lean` | Table 1: the five face pyramids |
| `DictoNesting/Vol/Mix057.lean` | the exact solids of Table 2 and their volumes |
| `DictoNesting/*.lean`, `DehnCanon/*.lean`, `DictoHeptahedra/ZPhi.lean` | ℤ[φ] arithmetic, solution-set solids, convex hulls and extreme points, fan volumes |
| `scripts/mk_challenge.py` | writes `Challenge.lean` and `Solution.lean` from the library text |

The library modules are those of DICTO's Lean library, unchanged except: `Grp51/R052.lean` and `Rec078/Pyramids.lean`
gain the module header (`module`, `public import`, `@[expose] public section`), `Grp51/R052.lean` imports the three
modules it uses (`DictoNesting.Aristotle44`, `DictoNesting.Vol.Mix057`, `DictoNesting.Extreme`), and one note line on
the library's build was removed from its docstring. `Challenge.lean` copies their definitions and statements character
for character, with the namespaces renamed (`DictoHeptahedraProof`, `DehnCanon.Library`, `DictoNesting`,
`DictoNesting.Aristotle44`, `Grp51.R052` → `AristotlesPyramid`; `Rec078` → `AristotlesPyramid.FacePyramids`).

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`. The 22 theorems depend only on the axioms `propext`,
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
2012). The question, the proposal that Aristotle may have meant the Cleo-Icos, and the names Cleo-Icos, Antonius,
Admiral Caps and Dogstar are DICTO's, as are the Cleo-Icos and Antonius filling (#20), the icosahedral octet (Kaleidohedra
finding F21) and the exact Sunstar lattice (#42). The roofs of the dodecahedron are Euclid's (*Elements* XIII.17); the
dodecahedron–Dogstar tiling is G. W. Hart's (1996). The paper's main theorem uses the Splitting Theorem of J. H. Conway,
C. Radin and L. Sadun (1999); it is not formalised here. DICTO's entry PALOMAR-2026-11-26-000029 v1
(https://github.com/DICTOR-Master/platonic-fill-lean) treats the whole Platonic solids (no regular tetrahedron fills
space alone); this entry shares no theorem with it. The `DehnCanon` modules are from DICTO's entry
PALOMAR-2026-11-20-000003 (https://github.com/DICTOR-Master/dehn-canon-lean).

## Papers

- DICTO, *Aristotle's Pyramid* (paper #44), Zenodo, version 4, DICTO DOI: 10.5281/zenodo.23930107 (concept
  10.5281/zenodo.23529497).
- DICTO, *The FUJI Family* (#20), Zenodo, DICTO DOI: 10.5281/zenodo.23357896 (§5.6–5.7).
- DICTO, *Every Mix of the Platonic Solids Fills Space* (#47), Zenodo, DICTO DOI: 10.5281/zenodo.23551326.

## Licence

Apache-2.0 (see `LICENSE`). Copyright 2026 DICTO.

## Other work by DICTO

- ORCID (all works): https://orcid.org/0009-0001-2620-2036
- Website: https://dictospheres.com
