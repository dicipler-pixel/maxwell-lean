# Page-image checks: Arts. 616–617, 1873 vs 1881, and the 1873 errata

All observations below are from downloaded page images (Internet Archive `page/n<leaf>.jpg`), viewed 12–16 Dec 2026.
Nothing here is taken from OCR text. A printed-page number is recorded only when it appears in the image.

## Offset controls

| Scan | Leaf | Printed page seen | Offset (printed = leaf − k) |
|---|---:|---:|---:|
| `electricandmagne02maxwrich` (Treatise II, 1873) | n236 | 205 | 31 |
| `electricandmagne02maxwrich` | n266 | 235 | 31 |
| `electricandmagne02maxwrich` | n267 | 236 | 31 |
| `electricandmagne02maxwrich` | n30 (errata) | 1 (ERRATA. VOL. II.) | 29 |
| `treatiseonelect02maxwrich` (Treatise II, 1881) | n264 | 237 | 27 |
| `treatiseonelect02maxwrich` | n265 | 238 | 27 |
| `treatiseonelect02maxwrich` | n267 | 240 (Art. 619) | 27 |

The earlier note that 1881 Art. 616–617 is on leaves 267–268 is wrong: leaf 267 is printed p. 240 (Art. 619).
The Art. 616 text is on leaf 264 (printed p. 237) and Art. 617 on leaf 265 (printed p. 238).

## 1873 vol. II, Art. 616, printed p. 235 (leaf 266)

Header: `616.]   VECTOR-POTENTIAL OF CURRENTS.   235`.

- Text: "According to our hypothesis a, b, c are identical with μα, μβ, μγ respectively. We therefore obtain"
- (1) `4πμu = d²G/dxdy − d²F/dy² − d²F/dz² + d²H/dzdx`
- (2) `J = dF/dx + dG/dy + dH/dz`
- (3) `∇² = −(d²/dx² + d²/dy² + d²/dz²)` — footnote: "The negative sign is employed here in order to make our expressions consistent with those in which Quaternions are employed."
- (4) `4πμu = dJ/dx + ∇²F`, `4πμv = dJ/dy + ∇²G`, `4πμw = dJ/dz + ∇²H`
- (5) **as printed**: `F′ = (1/μ) ∭∭ (u/r) dx dy dz`, `G′ = (1/μ) ∭∭ (v/r) dx dy dz`, `H′ = (1/μ) ∭∭ (w/r) dx dy dz`
- (6) **as printed**: `χ = (4π/μ) ∭∭ (J/r) dx dy dz`
- (7) **as printed**: `F = F′ + dχ/dx`, `G = G′ + dχ/dy`, `H = H′ + dχ/dz` (plus sign)
- Text: "where r is the distance of the given point from the element x y z, and the integrations are to be extended over all space"; "The quantity χ disappears from the equations (A), and it is not related to any physical phenomenon. If we suppose it to be zero everywhere, J will also be zero everywhere, and equations (5), omitting the accents, will give the true values of the components of 𝔄."

## 1873 vol. II, Art. 617, printed p. 236 (leaf 267)

- "When the distribution of electric currents is given, there is one, and only one, distribution of the values of 𝔄, such that 𝔄 is everywhere finite and continuous, and satisfies the equations `∇²𝔄 = 4πμℭ`, `S.∇𝔄 = 0`, and vanishes at an infinite distance from the electric system. This value is that given by equations (5), which may be written `𝔄 = (1/μ) ∭∭ (ℭ/r) dx dy dz`."
- So the printed 1873 Art. 617 has `1/μ` in front of the vector integral, inconsistent with the `4πμℭ` two lines above.

## 1873 vol. II errata, leaf 30 (printed "ERRATA. VOL. II." p. 1)

- `p. 222, l. 9 from bottom, for −d𝔄/dt or 𝔄 read −d𝔄/dt or −𝔄.`
- `p. 235, equations (5), for 1/μ read μ ; and in (6) for 4π/μ read 1/(4π).`
- (Other lines on the page are not reproduced here; the page also corrects pp. 11–67, 120–208, 245–265.)
- Leaf 31 is the continuation; it starts at p. 277 and does not contain the p. 235 items.

With the errata applied, 1873 (5) is `F′ = μ ∭∭ (u/r)` and (6) is `χ = (1/(4π)) ∭∭ (J/r)`; then (7) `F = F′ + dχ/dx` implies `div F = div F′ + Δχ = μ·4πu + (−4πJ)` ... consistent with (4) `4πμu = dJ/dx + ∇²F` and `J = div 𝔄`. The printed 1873 Art. 617 `𝔄 = (1/μ)∭ℭ/r` is not corrected by any line on either errata leaf (checked leaves 30 and 31); the 1881 printing has `μ` there.

## 1881 vol. II, Art. 616, printed p. 237 (leaf 264)

Header: `616.]   VECTOR-POTENTIAL OF CURRENTS.   237`.

- (1)–(4) identical to 1873.
- (5) `F′ = μ ∭∭ (u/r) dx dy dz`, `G′ = μ ∭∭ (v/r) dx dy dz`, `H′ = μ ∭∭ (w/r) dx dy dz` (μ multiplying).
- (6) `χ = (1/(4π)) ∭∭ (J/r) dx dy dz`.
- (7) `F = F′ − dχ/dx`, `G = G′ − dχ/dy`, `H = H′ − dχ/dz` (minus sign).
- Text identical to 1873 otherwise ("The quantity χ disappears from the equations (A) ...").

## 1881 vol. II, Art. 617, printed p. 238 (leaf 265)

- Same wording as 1873, with `∇²𝔄 = 4πμℭ`, `S.∇𝔄 = 0`, and the vector integral printed as `𝔄 = μ ∭∭ (ℭ/r) dx dy dz` (μ multiplying), matching its own `4πμℭ`.
- Art. 618, p. 238 (leaf 265): the symbol table begins with rows: radius vector ρ (x y z); electromagnetic momentum 𝔄 (F G H); magnetic induction 𝔅 (a b c); (total) electric current ℭ (u v w); electric displacement 𝔇 (f g h). The Fraktur-G row ("velocity of a point") is not on p. 238; the table continues on the next page (not yet checked).

## Consequence for the Lean record

`Maxwell/Statements.lean` describes Art. 616 as `χ = (1/4π) ∭ J/r` and notes the errata. `Maxwell.Treatise.NewtonianPotential` defines `newtonPotential C i x = ∫ y, C y i / ‖x − y‖` (Euclidean `eNorm`), i.e. the (5) integral with μ = 1. The Lean sign convention `maxwellNabla2 = −Δ` matches eq. (3). The open statement `NewtonianPotentialSolvesPoisson` asserts `maxwellNabla2 P = 4π C`, i.e. `−ΔP = 4πC`, which is the corrected (5)+(4) sign.
