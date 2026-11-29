import Paper.OddCore
import Paper.AllChecks

namespace FourRow.Paper

theorem no_odd_ten {q : Nat} (hq : 11≤q) (ho : q%2=1) : ¬Admits q 10 :=
  no_odd_ten_with certified_obstructions hq ho

theorem odd_exact {q : Nat} (hq : 25≤q) (ho : q%2=1) : ExactNumber q 11 :=
  odd_exact_with certified_obstructions hq ho

theorem eventual_exact {q : Nat} (hq : 31≤q) : ExactNumber q (tailValue q) :=
  eventual_exact_with certified_obstructions hq

end FourRow.Paper
