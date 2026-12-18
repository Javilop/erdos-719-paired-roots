import RaizAdjacent

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Delete the union of a specified set of vertices W. A local matching
and a cover hitting all rows touching W outside that matching allow
restoration with no loss whenever the matching pays for the cover. -/
theorem remove (q : Q ⊆ zone E G U) (i : Q ⊆ zone E G W)
    (m : Match E Q) (l : Live E Q) (a : C.card ≤ Q.card)
    (h : ∀ e ∈ zone E G U, e ∉ Q → Hit E W e → Hit E C e)
    (b : Weak E (zone E G (U \ W)) d) : Weak E (zone E G U) d := by
  obtain ⟨P,D,⟨p,j,c⟩,w⟩ := b
  have sep := clear_drop i p
  refine ⟨Q ∪ P,C ∪ D,⟨union_subset q (p.trans (zone_mono sdiff_subset)),
    m.glue j sep,?_⟩,?_⟩
  · intro e z
    obtain ⟨g,f⟩ := mem_sdiff.mp z
    by_cases k : Hit E W e
    · obtain ⟨v,x,y⟩ := h e g (fun s => f (mem_union_left _ s)) k
      exact ⟨v,x,mem_union_left _ y⟩
    obtain ⟨e',u⟩ := mem_filter.mp g
    have r : E e ⊆ U \ W := fun x z' =>
      mem_sdiff.mpr ⟨u z',fun s => k ⟨x,z',s⟩⟩
    obtain ⟨v,x,y⟩ := c e (mem_sdiff.mpr ⟨mem_filter.mpr ⟨e',r⟩,
      fun s => f (mem_union_right _ s)⟩)
    exact ⟨v,x,mem_union_right _ y⟩
  rw [card_union_of_disjoint (apart l sep)]
  have t := card_union_le C D
  omega

variable {e f : α}

/-- Section 12. The two disjoint rows are zy and uv. Every other row
meeting uv hits zy, which follows from the two internal degrees. -/
theorem short_path (g : e ∈ zone E G U) (k : f ∈ zone E G U)
    (r : (E e).card = 2) (t : (E f).Nonempty) (a : Disjoint (E e) (E f))
    (inside : ∀ i ∈ zone E G U, i ≠ f → Hit E (E f) i → Hit E (E e) i)
    (h : Weak E (zone E G (U \ (E e ∪ E f))) d) : Weak E (zone E G U) d := by
  have ne : e ≠ f := by
    obtain ⟨x,j⟩ := t
    intro w
    exact disjoint_left.mp a (w.symm ▸ j) j
  have m : Match E {e,f} := by
    apply (single_row E f).push
    intro i z x u v
    exact disjoint_left.mp a u ((mem_singleton.mp z) ▸ v)
  have l : Live E {e,f} := by
    intro x z
    rcases mem_insert.mp z with rfl|z
    · exact card_pos.mp (by omega)
    rw [mem_singleton.mp z]
    exact t
  have sub : ∀ H : Finset α, e ∈ H → f ∈ H → ({e,f} : Finset α) ⊆ H :=
    fun H x y => insert_subset x (singleton_subset_iff.mpr y)
  have w : ({e,f} : Finset α) ⊆ zone E G (E e ∪ E f) :=
    sub _ (mem_filter.mpr ⟨(mem_filter.mp g).1,subset_union_left⟩)
      (mem_filter.mpr ⟨(mem_filter.mp k).1,subset_union_right⟩)
  apply remove (sub _ g k) w m l (C := E e) (by simp [r,ne]) _ h
  intro i z b u
  obtain ⟨v,x,y⟩ := u
  rcases mem_union.mp y with c|c
  · exact ⟨v,x,c⟩
  exact inside i z (fun s => b (by simp [s])) ⟨v,x,c⟩

end Sauer.Roots
