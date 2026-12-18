import RaizPrivate

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {s : Bool}

/-- Positions available to a variable. An automatically protected vertex
gets a private singleton, whereas every active variable has two roots. -/
def slots (r : Finset β → Bool → β) (C : Finset β) : Finset β :=
  if C.card = 1 then C else {r C false,r C true}

theorem slots_small (r : Finset β → Bool → β) (C : Finset β) :
    (slots r C).card ≤ 2 := by
  unfold slots
  split
  · omega
  exact card_le_two

theorem slot {b : Bool} (k : 1 < C.card) : r C b ∈ slots r C := by
  rw [slots,if_neg (by omega)]
  cases b <;> simp

/-- A position v protecting x. It is either x itself (high), or an
adjacent light vertex that protects x whenever it is retained. -/
structure Tag (E : α → Finset β) (G : Finset α) (B D I : Finset β)
    (r : Finset β → Bool → β) (x : β) (C : Finset β) (v : β) (s : Bool) : Prop where
  high : x ∈ D
  placed : v ∈ B \ I
  seat : v ∈ slots r C
  owner : v = x ∨ (v ∉ D ∧ v ∈ near E G x)
  safe : ∀ p, p C = s → Protected E G (roots (marks E G I) (B \ I) r p) D x

theorem Tag.unique {C' : Finset β} {s' : Bool} (t : Tag E G B D I r x C v s)
    (t' : Tag E G B D I r y C' v s') (a : Best E G B D I) (h : Graph E G B D) :
    x = y := by
  rcases t.owner with b|⟨d,k⟩ <;> rcases t'.owner with c|⟨l,m⟩
  · exact b.symm.trans c
  · exact (l (b.symm ▸ t.high)).elim
  · exact (d (c.symm ▸ t'.high)).elim
  exact a.only h t.placed d (near_symm k) (mem_sdiff.mp (a.toValid.ready h t.high)).2
    (near_symm m) (mem_sdiff.mp (a.toValid.ready h t'.high)).2

theorem Best.direct (a : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (d : x ∈ D)
    (serv : (marks E G I x).Nonempty) :
    ∃ C v s, Tag E G B D I r x C v s := by
  have j := a.toValid.ready h d
  by_cases k : ∃ U ∈ blocks (marks E G I) (B \ I), ∃ b, r U b = x
  · obtain ⟨U,u,b,z⟩ := k
    have xi : x ∈ U := z ▸ l.here U u b
    obtain ⟨i,t⟩ := serv
    obtain ⟨y,e,w,_⟩ := (mem_blocks.mp u).mate xi t
    have n : 1 < U.card := one_lt_card.mpr ⟨y,e,x,xi,w⟩
    refine ⟨U,x,!b,d,j,z ▸ (slot (r := r) (b := b) n),.inl rfl,?_⟩
    intro p c g
    have q := (l.value u xi (p := p)).mp g
    rw [c] at q
    have m := l.separate U u b (z.trans q.symm)
    rw [z] at m
    rw [m] at t
    exact (notMem_empty _ t).elim
  refine ⟨{x},x,false,d,j,by simp [slots],.inl rfl,?_⟩
  intro p _ z
  obtain ⟨U,u,c⟩ := mem_image.mp z
  exact (k ⟨U,u,p U,c⟩).elim

theorem Best.tag (a : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (d : x ∈ flex E G D) :
    ∃ C v s, Tag E G B D I r x C v s := by
  obtain ⟨g,v,i,j⟩ := mem_flex.mp d
  by_cases k : (marks E G I x).Nonempty
  · exact a.direct h l g k
  have xi : v ∈ B \ I := mem_sdiff.mpr ⟨h.scope i,fun m => k ⟨_,mem_marks.mpr ⟨i,m⟩⟩⟩
  obtain ⟨C,c,b,e⟩ := a.expose h xi j g (not_nonempty_iff_eq_empty.mp k) i l
  obtain ⟨u,t⟩ := a.has_mark xi j
  have vi : v ∈ C := e ▸ l.here _ c b
  obtain ⟨y,f,w,_⟩ := (mem_blocks.mp c).mate vi t
  have n : 1 < C.card := one_lt_card.mpr ⟨y,f,v,vi,w⟩
  refine ⟨C,v,b,g,xi,e ▸ (slot (r := r) (b := b) n),.inr ⟨j,i⟩,?_⟩
  intro p m
  exact a.protects h (l.inside p) i j ((l.value c vi).mpr (by rw [m,e]))

end Sauer.Roots
