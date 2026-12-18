import RaizHeads
import RaizExchange

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {r : Finset β → Bool → β} {p : Finset β → Bool}

omit [DecidableEq α] in
theorem Valid.independent (a : Valid E G B D I) (h : Graph E G B D) (g : e ∈ G) :
    Hit E (B \ I) e := by
  obtain ⟨x,y,d,t⟩ := card_eq_two.mp (h.pairs e g)
  have i : x ∈ E e := by simp [t]
  have j : y ∈ E e := by simp [t]
  by_cases k : x ∈ I
  · have l : y ∉ I := fun m => a.free x k y m (mem_near.mpr ⟨d.symm,e,g,i,j⟩)
    exact ⟨y,j,mem_sdiff.mpr ⟨h.range e g j,l⟩⟩
  exact ⟨x,i,mem_sdiff.mpr ⟨h.range e g i,k⟩⟩

/-- Sections 3 and 4. Every ordering gives the injection needed for the
crossing argument. Hall supplies all heads together and the incidence at
a root is forced, since that root has at most one available mark. -/
theorem Selection.routing [Nonempty α] (l : Selection (marks E G I) (B \ I) r)
    (a : Valid E G B D I) (h : Graph E G B D) (p : Finset β → Bool) :
    Routed E G (B \ I) (roots (marks E G I) (B \ I) r p)
      (roots (marks E G I) (B \ I) r (opposite p)) := by
  let T := marks E G I
  let U := roots T (B \ I) r p
  let V := roots T (B \ I) r (opposite p)
  let W := (B \ I) \ V
  obtain ⟨f,inj,hit⟩ := l.assign (opposite p)
  have pick (i : ↥W) := h.find (mem_marks.mp (hit i)).1
  choose g ok ends using pick
  let mark (x : β) := if t : x ∈ W then f ⟨x,t⟩ else x
  let label (x : β) := if t : x ∈ W then g ⟨x,t⟩ else Classical.arbitrary α
  have ki (x) (i : x ∈ W) : label x ∈ G := by
    simpa only [label,dif_pos i] using ok ⟨x,i⟩
  have ke (x) (i : x ∈ W) : E (label x) = {x,mark x} := by
    simpa only [label,mark,dif_pos i] using ends ⟨x,i⟩
  have km (x) (i : x ∈ W) : mark x ∈ marks E G I x := by
    simpa only [mark,dif_pos i] using hit ⟨x,i⟩
  have frame : Heads E G (B \ I) U V label mark := by
    refine ⟨l.inside _,?_,fun _ j => a.independent h j,ki,ke,?_,?_,?_⟩
    · have eq : U.card = V.card := (l.size p).trans (l.size (opposite p)).symm
      rw [card_sdiff_of_subset (show U ⊆ B \ I from l.inside _),
        card_sdiff_of_subset (show V ⊆ B \ I from l.inside _),eq]
    · intro x i k
      exact (mem_sdiff.mp k).2 (mem_marks.mp (km x i)).2
    · intro x i y j g'
      show x = y
      have ix : x ∈ W := i
      have jy : y ∈ W := j
      simp only [mark,dif_pos ix,dif_pos jy] at g'
      exact congrArg Subtype.val (inj g')
    intro e j x k xu z w o
    have iz : z ∈ I := of_not_not fun m => o (mem_sdiff.mpr ⟨h.range e j w,m⟩)
    have d : x ≠ z := fun c => (mem_sdiff.mp (l.inside p xu)).2 (c.symm ▸ iz)
    have zt : z ∈ marks E G I x := mem_marks.mpr ⟨mem_near.mpr ⟨d.symm,e,j,k,w⟩,iz⟩
    obtain ⟨xw,small⟩ := l.distinct (p := p) xu zt
    have u := card_le_one_iff.mp small (km x xw) zt
    refine ⟨xw,h.simple (ki x xw) j ?_⟩
    rw [ke x xw,u,h.ends j k w d]
  exact frame.route

end Sauer.Roots
