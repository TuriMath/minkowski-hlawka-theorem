import Theorems.MinkowskiHlawka.A
import Theorems.MinkowskiHlawka.Lemmas.Wiring
import Theorems.MinkowskiHlawka.Lemmas.Selection

/-!
# Minkowski–Hlawka theorem: proof (issue #1, assembly #7)

Route: reduction and ball volumes (`Lemmas/Reduction`, `Lemmas/Ball`), the mod-`p` lattice family
and its averaging (`Lemmas/Family`, `Lemmas/Averaging`), primitive vectors via Möbius inversion
(`Lemmas/Primitive`), ±v pairing (`Lemmas/Pairing`, `Lemmas/Wiring`), and a Mahler-type selection
for attainment of the bound (`Lemmas/Selection`, `Lemmas/SelCount`, `Lemmas/SelLimit`).
-/

namespace TuriMath.MinkowskiHlawka

theorem main : A.Statement := fun n hn =>
  Lemmas.exists_lattice_of_selection hn (Lemmas.selection n)

end TuriMath.MinkowskiHlawka
