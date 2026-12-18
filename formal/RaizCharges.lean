import RaizResidual
import RaizRoute

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

variable {ι : Type*} [DecidableEq ι] {F : ι → Finset β} {K : Finset ι}
variable {Y₁ Y₂ : Finset β}

theorem left_of_charge (x : Disjoint C X) (y : Disjoint C (fee E G D U Y))
    (d : C ⊆ D) (n : ¬∃ t ∈ C, Protected E G U D t) :
    C ⊆ D \ (X ∪ Y) := by
  intro t i
  refine mem_sdiff.mpr ⟨d i,?_⟩
  intro m
  rcases mem_union.mp m with u|u
  · exact disjoint_left.mp x i u
  exact disjoint_left.mp y i (mem_fee.mpr ⟨u,fun a => n ⟨_,i,a⟩⟩)

omit [DecidableEq ι] in
theorem Controls.first (c : Controls E G D X Y Z F K) (a : Best E G B D I)
    (h : Graph E G B D) (u : U ⊆ B \ I) (k : Orders E G D U V F K) :
    Strong E (zone E G ((U \ (X ∪ Z)) \ fee E G D U Y)) 0 := by
  apply a.residual h u (union_subset c.x c.z) ((fee_sub _ _ _ _ _).trans c.y_high)
  intro C d x y t
  by_contra n
  have x' : Disjoint C X := disjoint_left.mpr fun _ j g =>
    disjoint_left.mp x j (mem_union_left _ g)
  obtain ⟨i,m,e,r⟩ := c.breaks C (left_of_charge x' y d n) t
  rcases r with r|⟨z,j,l⟩
  · obtain ⟨v,f,p⟩ := k.first_side i m r
    exact n ⟨_,e f,p⟩
  exact disjoint_left.mp x j (mem_union_right _ l)

omit [DecidableEq ι] in
theorem Controls.second (c : Controls E G D X Y Z F K) (a : Best E G B D I)
    (h : Graph E G B D) (v : V ⊆ B \ I) (k : Orders E G D U V F K) :
    Strong E (zone E G ((V \ X) \ fee E G D V Y)) 0 := by
  apply a.residual h v c.x ((fee_sub _ _ _ _ _).trans c.y_high)
  intro C d x y t
  by_contra n
  obtain ⟨i,m,e,_⟩ := c.breaks C (left_of_charge x y d n) t
  obtain ⟨w,f,p⟩ := k.second_side i m
  exact n ⟨_,e f,p⟩

variable [DecidableEq α]

/-- Supply both crossing orientations and the financed residual systems
from the graph and its controls alone. -/
theorem Controls.sides [Nonempty α] [Nonempty β] (c : Controls E G D X Y Z F K)
    (h : Graph E G B D) :
    ∃ A U V Y₁ Y₂, Routed E G A U V ∧ Routed E G A V U ∧
      Disjoint Y₁ Y₂ ∧ Y₁ ∪ Y₂ ⊆ Y ∧
      Strong E (zone E G ((U \ (X ∪ Z)) \ Y₁)) 0 ∧
      Strong E (zone E G ((V \ X) \ Y₂)) 0 := by
  obtain ⟨I,a⟩ := best_marks E G B D
  obtain ⟨r,l⟩ := select_roots (a.toValid.narrow h)
  obtain ⟨p,k⟩ := a.orders h l c.groups c.active
  have one := l.routing a.toValid h (opposite p)
  rw [opposite_twice] at one
  have two := l.routing a.toValid h p
  refine ⟨_,_,_,_,_,one,two,k.fee_disjoint c.y,?_,?_,?_⟩
  · exact union_subset (fee_sub _ _ _ _ _) (fee_sub _ _ _ _ _)
  · exact c.first a h (l.inside _) k
  exact c.second a h (l.inside _) k

end Sauer.Roots
