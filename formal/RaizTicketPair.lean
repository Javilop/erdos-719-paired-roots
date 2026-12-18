import RaizTickets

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


structure Ticket (E : α → Finset β) (G : Finset α) (D I : Finset β) (i : β × β) : Prop where
  high : i.1 ∈ D
  valid : i.2 ∈ pool E G D I i.1

omit [DecidableEq α] in
theorem ticket (k : U ⊆ flex E G D) (v : i ∈ tickets E G D I U) : Ticket E G D I i :=
  ⟨(mem_flex.mp (k (mem_tickets.mp v).1)).1,quota_sub _ _ (mem_tickets.mp v).2⟩

omit [DecidableEq α] in
theorem Ticket.light (k : Ticket E G D I i) (d : i.2 ∉ D) :
    marks E G I i.1 = ∅ ∧ i.2 ∈ near E G i.1 := by
  have t := k.valid
  unfold pool at t
  split at t
  · exact ⟨by assumption,(mem_sdiff.mp t).1⟩
  exact (d ((mem_singleton.mp t).symm ▸ k.high)).elim

omit [DecidableEq α] in
theorem Ticket.heavy (k : Ticket E G D I i) (d : i.2 ∈ D) :
    (marks E G I i.1).Nonempty ∧ i.2 = i.1 := by
  have t := k.valid
  unfold pool at t
  split at t
  · exact ((mem_sdiff.mp t).2 d).elim
  exact ⟨nonempty_iff_ne_empty.mpr (by assumption),mem_singleton.mp t⟩

omit [DecidableEq α] in
theorem Ticket.free (k : Ticket E G D I i) (b : Best E G B D I)
    (h : Graph E G B D) : i.2 ∈ B \ I := by
  by_cases d : i.2 ∈ D
  · exact b.toValid.ready h d
  obtain ⟨z,l⟩ := k.light d
  exact mem_sdiff.mpr ⟨h.scope l,fun v => notMem_empty _ (z ▸ mem_marks.mpr ⟨l,v⟩)⟩

omit [DecidableEq α] in
theorem Ticket.unique (k : Ticket E G D I i) (l : Ticket E G D I j)
    (b : Best E G B D I) (h : Graph E G B D) (g : i.2 = j.2) : i = j := by
  refine Prod.ext ?_ g
  by_cases d : i.2 ∈ D
  · exact (k.heavy d).2.symm.trans (g.trans (l.heavy (g ▸ d)).2)
  exact b.only h (k.free b h) d (near_symm (k.light d).2)
    (mem_sdiff.mp (b.toValid.ready h k.high)).2
    (g.symm ▸ near_symm (l.light (g ▸ d)).2)
    (mem_sdiff.mp (b.toValid.ready h l.high)).2

omit [DecidableEq α] in
theorem tickets_pair (k : U ⊆ flex E G D) (l : U.Nonempty) (m : (tickets E G D I U).card = 2) :
    U.card = 2 ∧ Set.InjOn (Prod.fst : β × β → β) (↑(tickets E G D I U)) := by
  have u := tickets_size I k
  have w := card_pos.mpr l
  have ne : U.card ≠ 1 := fun v => by have := tickets_single I k v; omega
  refine ⟨by omega, card_image_iff.mp ?_⟩
  rw [tickets_image _ k]
  omega

omit [DecidableEq α] in
theorem tickets_only (k : U ⊆ flex E G D) (l : U.Nonempty)
    (m : (tickets E G D I U).card = 2) (t : i ∈ tickets E G D I U)
    (d : i.2 ∉ D) (e : v ∈ near E G i.1) (w : v ∉ D) : v = i.2 := by
  obtain ⟨n,j⟩ := tickets_pair k l m
  have b : (i.1,v) ∈ tickets E G D I U := by
    refine mem_tickets.mpr ⟨(mem_tickets.mp t).1,?_⟩
    have z := ((ticket k t).light d).1
    change v ∈ quota U (pool E G D I i.1)
    rw [pool,if_pos z]
    simpa [quota,n] using (mem_sdiff.mpr ⟨e,w⟩ : v ∈ near E G i.1 \ D)
  exact congrArg Prod.snd (j b t rfl)

end Sauer.Roots
