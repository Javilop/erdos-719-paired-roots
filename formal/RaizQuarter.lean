import RaizAdjacent

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {X Z : Finset β} {R S T B : Finset β}

/-- Two different routings on the same marked vertices suffice for the
quarter factor. The set X is the set of distinct branch vertices charged
in the first routing and spared in the second. -/
theorem quarter (h : Routed E G A R S) (k : Routed E G A S R)
    (i : Routed E G A T B) (j : Routed E G A B T)
    (xz : X ⊆ Z)
    (r : Strong E (zone E G (R \ X)) 0) (s : Strong E (zone E G S) 0)
    (t' : Strong E (zone E G (T \ (Z \ X))) 0) (b : Strong E (zone E G B) 0) :
    Weak E G (Z.card/4) := by
  have one := cross_allowance h k r.add_cost s
  have two := cross_allowance i j t'.add_cost b
  rw [card_sdiff_of_subset xz] at two
  have u := card_le_card xz
  by_cases a : 2 * X.card ≤ Z.card
  · exact one.mono (by omega)
  · exact two.mono (by omega)

end Sauer.Roots
