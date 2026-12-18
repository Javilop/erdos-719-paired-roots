import RaizCross

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- A head x of an oriented auxiliary edge is assigned a row label x joining x to
a mark mark x. Rows between marks are excluded. The last condition is (1). -/
structure Heads (E : α → Finset β) (G : Finset α) (A U V : Finset β)
    (label : β → α) (mark : β → β) : Prop where
  inside : V ⊆ A
  balance : (A \ U).card ≤ (A \ V).card
  independent : ∀ e ∈ G, Hit E A e
  available : ∀ x ∈ A \ V, label x ∈ G
  ends : ∀ x ∈ A \ V, E (label x) = {x, mark x}
  outside : ∀ x ∈ A \ V, mark x ∉ A
  once : ∀ x ∈ A \ V, ∀ y ∈ A \ V, mark x = mark y → x = y
  leaf : ∀ e ∈ G, ∀ x ∈ E e, x ∈ U → ∀ i ∈ E e, i ∉ A →
    x ∈ A \ V ∧ label x = e

variable {label : β → α} {mark : β → β}

omit [DecidableEq α] in
theorem Heads.inj (h : Heads E G A U V label mark) :
    Set.InjOn label ↑(A \ V) := by
  intro x i y j f
  have a : x ∈ E (label y) := by
    rw [← f, h.ends x i]
    exact mem_insert_self _ _
  rw [h.ends y j] at a
  rcases mem_insert.mp a with e|e
  · exact e
  · exact (h.outside y j ((mem_singleton.mp e) ▸ (mem_sdiff.mp i).1)).elim

theorem Heads.frame (h : Heads E G A U V label mark) :
    Frame E G A U V ((A \ V).image label) := by
  constructor
  · intro e i
    obtain ⟨x,a,rfl⟩ := mem_image.mp i
    exact h.available x a
  · intro e i f j v u w
    obtain ⟨x,a,rfl⟩ := mem_image.mp i
    obtain ⟨y,b,rfl⟩ := mem_image.mp j
    rw [h.ends x a] at u
    rw [h.ends y b] at w
    rcases mem_insert.mp u with rfl|u
    · rcases mem_insert.mp w with t|t
      · exact congrArg label t
      · exact (h.outside y b ((mem_singleton.mp t) ▸ (mem_sdiff.mp a).1)).elim
    · have r := mem_singleton.mp u
      rcases mem_insert.mp w with t|t
      · exact (h.outside x a ((t.symm.trans r) ▸ (mem_sdiff.mp b).1)).elim
      · exact congrArg label (h.once x a y b (r.symm.trans (mem_singleton.mp t)))
  · rw [card_image_of_injOn h.inj]
    exact h.balance
  · intro e i v u j
    obtain ⟨x,a,rfl⟩ := mem_image.mp i
    rw [h.ends x a] at u
    rcases mem_insert.mp u with t|t
    · exact (mem_sdiff.mp a).2 (t ▸ j)
    · exact h.outside x a ((mem_singleton.mp t) ▸ h.inside j)
  · intro e i
    obtain ⟨x,a,rfl⟩ := mem_image.mp i
    rw [h.ends x a]
    exact ⟨x,mem_insert_self _ _⟩
  · intro e i j
    by_cases b : Hit E (A \ U) e
    · exact .inl b
    right
    have inU : ∀ x ∈ E e, x ∈ A → x ∈ U := by
      intro x u a
      by_contra v
      exact b ⟨x,u,mem_sdiff.mpr ⟨a,v⟩⟩
    refine mem_filter.mpr ⟨i,?_⟩
    intro v t
    by_cases a : v ∈ A
    · exact inU v t a
    obtain ⟨x,u,w⟩ := h.independent e i
    obtain ⟨k,s⟩ := h.leaf e i x u (inU x u w) v t a
    exact (j (mem_image.mpr ⟨x,k,s⟩)).elim

theorem Heads.route (h : Heads E G A U V label mark) : Routed E G A U V :=
  ⟨_,h.frame⟩

end Sauer.Roots
