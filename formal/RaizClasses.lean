import RaizBranches
import RaizReps

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Membership in all odd cycles gives a direction-free description of
the positions available for a group. -/
def Together (E : α → Finset β) (G : Finset α) (D : Finset β) (x y : β) : Prop :=
  ∀ C ⊆ D, OddCycle E G C → (x ∈ C ↔ y ∈ C)

theorem Together.refl (E : α → Finset β) (G : Finset α) (D : Finset β) (x : β) :
    Together E G D x x := fun _ _ _ => Iff.rfl

theorem Together.symm (h : Together E G D x y) : Together E G D y x :=
  fun _ i c => (h _ i c).symm

theorem Together.trans (h : Together E G D x y) (k : Together E G D y z) :
    Together E G D x z := fun _ i c => (h _ i c).trans (k _ i c)

theorem Branches.link (a : Branches E G D Z) (j : x ∈ D) (u : x ∉ Z)
    (k : y ∈ D) (v : y ∉ Z) (i : y ∈ near E G x) : Together E G D x y :=
  fun _ d c => ⟨fun g => a.through d c g u (mem_inter.mpr ⟨i,k⟩),
    fun g => a.through d c g v (mem_inter.mpr ⟨near_symm i,j⟩)⟩

noncomputable def corridor (E : α → Finset β) (G : Finset α) (D Z : Finset β)
    (x : β) : Finset β := by
  classical
  exact (flex E G D \ Z).filter (Together E G D x)

theorem mem_corridor :
    y ∈ corridor E G D Z x ↔ y ∈ flex E G D ∧ y ∉ Z ∧ Together E G D x y := by
  classical
  simp only [corridor,mem_filter,mem_sdiff,and_assoc]

theorem Together.eq_corridor (h : Together E G D x y) (Z : Finset β) :
    corridor E G D Z x = corridor E G D Z y := by
  ext v
  rw [mem_corridor,mem_corridor]
  exact ⟨fun ⟨j,k,l⟩ => ⟨j,k,h.symm.trans l⟩,fun ⟨j,k,l⟩ => ⟨j,k,h.trans l⟩⟩

noncomputable def corridors (E : α → Finset β) (G : Finset α) (D Z : Finset β) :
    Finset (Finset β) :=
  (D.image (corridor E G D Z)).filter fun U => 2 ≤ U.card

theorem mem_corridors :
    U ∈ corridors E G D Z ↔ (∃ x ∈ D, corridor E G D Z x = U) ∧ 2 ≤ U.card := by
  simp only [corridors,mem_filter,mem_image]

theorem corridor_sub (i : U ∈ corridors E G D Z) : U ⊆ flex E G D := by
  obtain ⟨⟨x,_,rfl⟩,_⟩ := mem_corridors.mp i
  exact fun _ j => (mem_corridor.mp j).1

theorem corridor_groups (E : α → Finset β) (G : Finset α) (D Z : Finset β) :
    Groups id (corridors E G D Z) := by
  constructor
  · intro U i V j x a b
    obtain ⟨⟨y,_,rfl⟩,_⟩ := mem_corridors.mp i
    obtain ⟨⟨z,_,rfl⟩,_⟩ := mem_corridors.mp j
    have u := (mem_corridor.mp a).2.2
    have v := (mem_corridor.mp b).2.2
    exact (u.trans v.symm).eq_corridor _
  · intro U i
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_corridors.mp i).2)
  intro U i _ _ l _
  exact ((mem_corridors.mp i).2.not_gt l).elim

end Sauer.Roots
