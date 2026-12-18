import RaizOrient
import RaizGlue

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


/-- Use every available alternate light position, so any such alternate
automatically raises a two-position row to a row of size at least three. -/
def pool (E : α → Finset β) (G : Finset α) (D I : Finset β) (x : β) : Finset β :=
  if marks E G I x = ∅ then near E G x \ D else {x}

omit [DecidableEq α] in
theorem pool_live (I : Finset β) (h : x ∈ flex E G D) : (pool E G D I x).Nonempty := by
  unfold pool
  split
  · exact (mem_filter.mp h).2
  exact singleton_nonempty _

noncomputable def quota (U F : Finset β) : Finset β := by
  classical
  exact if h : U.card = 1 ∧ F.Nonempty then {Classical.choose h.2} else F

omit [DecidableEq α] [DecidableEq β] in
theorem quota_sub (U F : Finset β) : quota U F ⊆ F := by
  classical
  unfold quota
  split
  · rename_i h
    exact singleton_subset_iff.mpr (Classical.choose_spec h.2)
  exact Subset.rfl

omit [DecidableEq α] [DecidableEq β] in
theorem quota_live (U : Finset β) (f : W.Nonempty) : (quota U W).Nonempty := by
  classical
  unfold quota
  split
  · exact singleton_nonempty _
  exact f

noncomputable def tickets (E : α → Finset β) (G : Finset α) (D I U : Finset β) :
    Finset (β × β) :=
  U.biUnion fun x => (quota U (pool E G D I x)).image (Prod.mk x)

omit [DecidableEq α] in
theorem mem_tickets : i ∈ tickets E G D I U ↔
    i.1 ∈ U ∧ i.2 ∈ quota U (pool E G D I i.1) := by
  rcases i with ⟨x,y⟩
  simp [tickets]

omit [DecidableEq α] in
theorem tickets_image (I : Finset β) (k : U ⊆ flex E G D) :
    (tickets E G D I U).image Prod.fst = U := by
  apply Subset.antisymm
  · intro x j
    obtain ⟨i,v,rfl⟩ := mem_image.mp j
    exact (mem_tickets.mp v).1
  intro x j
  obtain ⟨v,t⟩ := quota_live U (pool_live I (k j))
  exact mem_image.mpr ⟨(x,v),mem_tickets.mpr ⟨j,t⟩,rfl⟩

omit [DecidableEq α] in
theorem tickets_size (I : Finset β) (k : U ⊆ flex E G D) :
    U.card ≤ (tickets E G D I U).card :=
  (congrArg card (tickets_image I k)).symm.trans_le card_image_le

omit [DecidableEq α] in
theorem tickets_single (I : Finset β) (k : U ⊆ flex E G D) (u : U.card = 1) :
    (tickets E G D I U).card = 1 := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp u
  have t := pool_live I (k (mem_singleton_self _))
  simp [tickets,quota,t]

omit [DecidableEq α] in
theorem Groups.tickets (g : Groups id K) (I : Finset β)
    (k : ∀ F ∈ K, F ⊆ flex E G D) : Groups (tickets E G D I) K := by
  constructor
  · intro U u V v i j t
    exact g.separate _ u _ v _ (mem_tickets.mp j).1 (mem_tickets.mp t).1
  · intro U u
    exact card_pos.mp ((card_pos.mpr (g.live _ u)).trans_le (tickets_size I (k U u)))
  intro U u V v m n
  exact g.single _ u _ v ((tickets_size I (k _ u)).trans_lt m)
    ((tickets_size I (k _ v)).trans_lt n)

end Sauer.Roots
