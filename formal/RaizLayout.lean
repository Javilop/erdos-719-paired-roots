import RaizCoord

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


def Layout (E : α → Finset β) (G : Finset α) (B D I : Finset β)
    (r : Finset β → Bool → β) (a : β × β → Finset β) (s : β × β → Bool) : Prop :=
  ∀ i, Ticket E G D I i → Coord E G B D I r i (a i) (s i)

omit [DecidableEq α] in
theorem layout (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) :
    ∃ a s, Layout E G B D I r a s := by
  classical
  have f (i : β × β) : ∃ C v, Ticket E G D I i → Coord E G B D I r i C v := by
    by_cases g : Ticket E G D I i
    · obtain ⟨C,v,w⟩ := g.coord b h l
      exact ⟨_,_,fun _ => w⟩
    exact ⟨∅,false,fun j => (g j).elim⟩
  choose a s w using f
  exact ⟨_,_,w⟩

omit [DecidableEq α] in
theorem Layout.twice (w : Layout E G B D I r a s) (b : Best E G B D I) (h : Graph E G B D)
    (k : ∀ F ∈ K, F ⊆ flex E G D) : Twice (K.biUnion (tickets E G D I)) a := by
  intro C
  let W := (K.biUnion (tickets E G D I)).filter fun i => a i = C
  have live (i) (u : i ∈ W) : Ticket E G D I i := by
    obtain ⟨F,z,m⟩ := mem_biUnion.mp (mem_filter.mp u).1
    exact ticket (k _ z) m
  have inj : Set.InjOn (Prod.snd : β × β → β) ↑W :=
    fun _ i _ j g => (live _ i).unique (live _ j) b h g
  have sub : W.image Prod.snd ⊆ slots r C := by
    intro x g
    obtain ⟨i,u,rfl⟩ := mem_image.mp g
    exact (mem_filter.mp u).2 ▸ (w i (live _ u)).tag.seat
  change W.card ≤ 2
  rw [← card_image_of_injOn inj]
  exact (card_le_card sub).trans (slots_small _ _)

omit [DecidableEq α] in
theorem Layout.repeat_index (w : Layout E G B D I r a s)
    (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r)
    (u : Ticket E G D I i) (v' : Ticket E G D I j) (d : i ≠ j) (m : a i = a j)
    (n : s i = s j) : a i ∈ blocks (marks E G I) (B \ I) ∧ i.2 ∈ a i ∧ j.2 ∈ a i ∧
      ((i.2 ∉ D ∧ j.2 ∈ D) ∨ (i.2 ∈ D ∧ j.2 ∉ D)) := by
  have ne : i.2 ≠ j.2 := fun z => d (u.unique v' b h z)
  have f := w _ u
  have g : Coord E G B D I r j (a i) (s i) := by rw [m,n]; exact w _ v'
  have len : (a i).card ≠ 1 := by
    intro z
    have one := f.tag.seat
    have two := g.tag.seat
    rw [slots,if_pos z] at one two
    exact ne (card_le_one_iff.mp z.le one two)
  obtain ⟨k,x1⟩ := f.index len
  have x2 := (g.index len).2

  refine ⟨k,?_,?_,?_⟩
  · rw [← x1]
    exact l.here _ k _
  · rw [← x2]
    exact l.here _ k _
  have bad : (if i.2 ∈ D then !(s i) else s i) ≠ (if j.2 ∈ D then !(s i) else s i) :=
    fun z => ne (x1.symm.trans ((congrArg (r (a i)) z).trans x2))
  by_cases di : i.2 ∈ D <;> by_cases dj : j.2 ∈ D <;> simp [di,dj] at bad ⊢

end Sauer.Roots
