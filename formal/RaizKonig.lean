import RaizHall

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Distinct exterior neighbours give a matching that pays for C.
The last property keeps its support explicit. -/
theorem exterior (E : α → Finset β) (G : Finset α) (C : Finset β)
    (f : ↥C → β) (inj : Function.Injective f) (outside : ∀ i, f i ∉ C)
    (pick : ∀ i : ↥C, ∃ e ∈ G, E e = {i.val,f i}) :
    ∃ M ⊆ G, Match E M ∧ M.card = C.card ∧
      ∀ e ∈ M, ∃ i : ↥C, E e = {i.val,f i} := by
  classical
  choose g ok ends using pick
  have meet (i j : ↥C) (x : β) (u : x ∈ E (g i)) (v : x ∈ E (g j)) : i = j := by
    rw [ends i] at u
    rw [ends j] at v
    rcases mem_insert.mp u with rfl|a
    · rcases mem_insert.mp v with b|b
      · exact Subtype.ext b
      · exact (outside j ((mem_singleton.mp b) ▸ i.property)).elim
    have d := mem_singleton.mp a
    rcases mem_insert.mp v with b|b
    · exact (outside i ((b.symm.trans d) ▸ j.property)).elim
    exact inj (d.symm.trans (mem_singleton.mp b))
  have one : Function.Injective g := by
    intro i j k
    have z : i.val ∈ E (g i) := by simp [ends]
    exact meet i j _ z (k ▸ z)
  refine ⟨univ.image g,?_,?_,?_,?_⟩
  · intro e h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ok i
  · intro e a d b x u v
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact congrArg g (meet i j _ u v)
  · rw [card_image_of_injective _ one,card_univ,Fintype.card_coe]
  · intro e h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨i,ends i⟩

/-- Kőnig's cover theorem, in the form needed for the two root systems. -/
theorem konig (b : Bi E G) : Strong E G 0 := by
  obtain ⟨f,h⟩ := b
  obtain ⟨C,c,m⟩ := h.exists_min
  obtain ⟨y,i,n⟩ := representatives C (spare E G C) (fun _ s => h.hall c m s)
  have pick (x : ↥C) : ∃ e ∈ G, E e = {x.val,y x} := by
    obtain ⟨e,g,a,_⟩ := h.spare_edge x.property (n x)
    exact ⟨e,g,a⟩
  obtain ⟨M,k,j,t,_⟩ := exterior E G C y i (fun x => (mem_spare.mp (n x)).2) pick
  exact ⟨_,k,j,_,c,by omega⟩

end Sauer.Roots
