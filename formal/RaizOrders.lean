import RaizTags
import RaizForest

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {r : Finset β → Bool → β} {p : Finset β → Bool}

/-- Sections 5 and 6. The chosen orders yield literals, and no variable
has more occurrences than it has designated positions. -/
theorem Best.literals (a : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) :
    ∃ (f : β → Finset β) (s : β → Bool), Twice (flex E G D) f ∧
      ∀ (p : Finset β → Bool) x, x ∈ flex E G D → p (f x) = s x →
        Protected E G (roots (marks E G I) (B \ I) r p) D x := by
  classical
  have pick (x) : ∃ C v s, x ∈ flex E G D → Tag E G B D I r x C v s := by
    by_cases i : x ∈ flex E G D
    · obtain ⟨C,v,s,k⟩ := a.tag h l i
      exact ⟨C,v,s,fun _ => k⟩
    exact ⟨∅,x,false,fun k => (i k).elim⟩
  choose f v s tag using pick
  refine ⟨f,s,?_,fun p x i => (tag x i).safe p⟩
  intro C
  let W := (flex E G D).filter fun x => f x = C
  have u : Set.InjOn v ↑W := by
    intro x i y j c
    have tx := tag x (mem_filter.mp i).1
    have ty := tag y (mem_filter.mp j).1
    rw [c] at tx
    exact tx.unique ty a h
  have k : W.image v ⊆ slots r C := by
    intro z g
    obtain ⟨x,i,rfl⟩ := mem_image.mp g
    obtain ⟨d,e⟩ := mem_filter.mp i
    exact e ▸ (tag x d).seat
  change W.card ≤ 2
  rw [← card_image_of_injOn u]
  exact (card_le_card k).trans (slots_small _ _)

variable {ι : Type*} [DecidableEq ι] {F : ι → Finset β} {K : Finset ι}

/-- Every flexible vertex can be protected on at least one side. The
designated groups get one protected vertex on V and, for triples, on U. -/
structure Orders (E : α → Finset β) (G : Finset α) (D U V : Finset β)
    (F : ι → Finset β) (K : Finset ι) : Prop where
  local_choice : ∀ x ∈ flex E G D, Protected E G U D x ∨ Protected E G V D x
  first_side : ∀ e ∈ K, 3 ≤ (F e).card → ∃ x ∈ F e, Protected E G U D x
  second_side : ∀ e ∈ K, ∃ x ∈ F e, Protected E G V D x

theorem oppose (x y : Bool) : x ≠ y → (!x) = y := by
  cases x <;> cases y <;> decide

theorem Best.orders (a : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r)
    (g : Groups F K) (inside : ∀ e ∈ K, F e ⊆ flex E G D) :
    ∃ p, Orders E G D (roots (marks E G I) (B \ I) r (opposite p))
      (roots (marks E G I) (B \ I) r p) F K := by
  obtain ⟨f,s,t,c⟩ := a.literals h l
  have d : K.biUnion F ⊆ flex E G D := by
    intro x i
    obtain ⟨j,u,k⟩ := mem_biUnion.mp i
    exact inside _ u k
  obtain ⟨p,y⟩ := g.signed (t.sub d) s
  have rev (x) (w : p (f x) ≠ s x) : opposite p (f x) = s x := by
    exact oppose _ _ w
  refine ⟨p,?_,?_,?_⟩
  · intro x i
    by_cases k : p (f x) = s x
    · exact .inr (c _ x i k)
    exact .inl (c _ x i (rev _ k))
  · intro e i z
    obtain ⟨x,j,k⟩ := (y _ i).2 z
    exact ⟨_,j,c _ x (inside _ i j) (rev _ k)⟩
  intro e i
  obtain ⟨x,j,k⟩ := (y _ i).1
  exact ⟨_,j,c _ x (inside _ i j) k⟩

end Sauer.Roots
