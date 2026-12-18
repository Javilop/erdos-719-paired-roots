import RaizTicketPair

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


structure Coord (E : α → Finset β) (G : Finset α) (B D I : Finset β)
    (r : Finset β → Bool → β) (i : β × β) (C : Finset β) (b : Bool) : Prop where
  tag : Tag E G B D I r i.1 C i.2 b
  index : C.card ≠ 1 → C ∈ blocks (marks E G I) (B \ I) ∧
    r C (if i.2 ∈ D then !b else b) = i.2
  keep : i.2 ∉ D → ∀ p : Finset β → Bool,
    i.2 ∈ roots (marks E G I) (B \ I) r p ↔ p C = b

omit [DecidableEq α] in
theorem Ticket.coord (k : Ticket E G D I i) (a' : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) :
    ∃ C b, Coord E G B D I r i C b := by
  obtain ⟨x,v⟩ := i
  have j := k.free a' h
  have d : x ∈ D := k.high
  by_cases z : v ∈ D
  · have serv : (marks E G I x).Nonempty := (k.heavy z).1
    have vx : v = x := (k.heavy z).2
    subst v
    by_cases w : ∃ U ∈ blocks (marks E G I) (B \ I), ∃ b, r U b = x
    · obtain ⟨U,u,b,e⟩ := w
      have xi : x ∈ U := e ▸ l.here U u b
      obtain ⟨m,t⟩ := serv
      obtain ⟨y,f,q,_⟩ := (mem_blocks.mp u).mate xi t
      have n : 1 < U.card := one_lt_card.mpr ⟨y,f,x,xi,q⟩
      refine ⟨U,!b,⟨d,j,e ▸ (slot (r := r) (b := b) n),.inl rfl,?_⟩,
        fun _ => ⟨u,by simpa [d] using e⟩,fun g => (g d).elim⟩
      intro p c g
      have a := (l.value u xi (p := p)).mp g
      rw [c] at a
      have h' := l.separate U u b (e.trans a.symm)
      rw [e] at h'
      rw [h'] at t
      exact (notMem_empty _ t).elim
    refine ⟨{x},false,⟨d,j,by simp [slots],.inl rfl,?_⟩,
      fun v' => (v' (card_singleton _)).elim,fun g => (g d).elim⟩
    intro p _ v'
    obtain ⟨U,u,c⟩ := mem_image.mp v'
    exact (w ⟨U,u,p U,c⟩).elim
  obtain ⟨miss,m⟩ := k.light z
  obtain ⟨C,c,b,e⟩ := a'.expose h j z d miss m l
  obtain ⟨u,t⟩ := a'.has_mark j z
  change r C b = v at e
  change u ∈ marks E G I v at t
  have vi : v ∈ C := e ▸ l.here _ c b
  obtain ⟨y,f,w,_⟩ := (mem_blocks.mp c).mate vi t
  have n : 1 < C.card := one_lt_card.mpr ⟨y,f,v,vi,w⟩
  refine ⟨C,b,⟨d,j,e ▸ (slot (r := r) (b := b) n),.inr ⟨z,m⟩,?_⟩,
    fun _ => ⟨c,by simpa [z] using e⟩,?_⟩
  · intro p u'
    exact a'.protects h (l.inside p) m z ((l.value c vi).mpr (by rw [u',e]))
  intro _ p
  change v ∈ roots (marks E G I) (B \ I) r p ↔ p C = b
  rw [l.value c vi]
  refine ⟨fun g => of_not_not fun h' => ?_,fun k' => by rw [k',e]⟩
  have q := l.separate C c b (by rw [oppose b (p C) (Ne.symm h'),e,g])
  rw [e] at q
  exact notMem_empty _ (q ▸ t)

end Sauer.Roots
