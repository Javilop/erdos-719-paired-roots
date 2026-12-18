import RaizViews

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}
variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {K : Finset (Finset β)} {i j : β × β}
variable {a : β × β → Finset β} {s : β × β → Bool} {T : Finset (β × β)}

variable {f : β × β → β} {H J' Y' : Finset (β × β)} {R S : Finset β}


/-- Two routings for the same independent set of centres. Their
respective exceptional payments have complementary supports. -/
theorem sparse_clean [Nonempty α] [Nonempty β] (h : Graph E G B D)
    (z' : Branches E G D Z) (cl : Clean E G) (sp : Sparse E G Z) :
    Weak E G (Z.card/4) := by
  obtain ⟨J,k,t⟩ := (rows_scheme E G D Z).views Subset.rfl h z' cl
  obtain ⟨I,R,S,u⟩ := t J k (sp.sub sdiff_subset) (.inl Subset.rfl)
  have incl : Z ⊆ Z \ J ∪ J := by
    intro x g
    by_cases v : x ∈ J
    · exact mem_union_right _ v
    exact mem_union_left _ (mem_sdiff.mpr ⟨g,v⟩)
  obtain ⟨I',R',S',v⟩ := t (Z \ J) sdiff_subset (sp.sub sdiff_subset) (.inr incl)
  have one := cross_allowance u.route u.back u.left.add_cost (u.right_sparse Subset.rfl h z' sp)
  have two := cross_allowance v.route v.back v.left.add_cost (v.right_sparse Subset.rfl h z' sp)
  rw [card_sdiff_of_subset k] at two
  have n := card_le_card k
  by_cases a' : 2 * J.card ≤ Z.card
  · exact one.mono (by omega)
  exact two.mono (by omega)

omit [DecidableEq α] in
theorem pay_last (j : J ⊆ Z) (t : (Z \ W).card ≤ 1) :
    J ⊆ W ∨ Z ⊆ W ∪ J := by
  by_cases v : J ⊆ W
  · exact .inl v
  obtain ⟨x,g,k⟩ := not_subset.mp v
  right
  intro y i
  by_cases w : y ∈ W
  · exact mem_union_left _ w
  have eq := card_le_one_iff.mp t (mem_sdiff.mpr ⟨i,w⟩) (mem_sdiff.mpr ⟨j g,k⟩)
  exact mem_union_right _ (eq.symm ▸ g)

end Sauer.Roots
