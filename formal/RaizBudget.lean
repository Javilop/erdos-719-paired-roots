import LightPair

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Rows of the incidence system fully contained in the indicated vertex set. -/
def zone (E : α → Finset β) (G : Finset α) (U : Finset β) : Finset α :=
  G.filter fun e => E e ⊆ U

omit [DecidableEq α] in
theorem zone_sub (E : α → Finset β) (G : Finset α) (U : Finset β) :
    zone E G U ⊆ G := by
  classical
  exact filter_subset _ _

omit [DecidableEq α] in
theorem zone_mono (s : U ⊆ V) : zone E G U ⊆ zone E G V := by
  intro e h
  obtain ⟨i,j⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨i,j.trans s⟩

/-- All rows in the specified family are covered. -/
def Pays (E : α → Finset β) (G : Finset α) (C : Finset β) : Prop :=
  ∀ e ∈ G, Hit E C e

/-- An admissible matching with an exemption for its own rows. -/
def Witness (E : α → Finset β) (G P : Finset α) (C : Finset β) : Prop :=
  P ⊆ G ∧ Match E P ∧ Pays E (G \ P) C

/-- A weak cover with an integral allowance, zero for WKE. -/
def Weak (E : α → Finset β) (G : Finset α) (d : ℕ) : Prop :=
  ∃ P C, Witness E G P C ∧ C.card ≤ P.card + d

/-- Ordinary coverage. The matching finances the cover and is also covered. -/
def Strong (E : α → Finset β) (G : Finset α) (d : ℕ) : Prop :=
  ∃ P ⊆ G, Match E P ∧ ∃ C, Pays E G C ∧ C.card ≤ P.card + d

omit [DecidableEq α] [DecidableEq β] in
theorem Pays.sub (h : Pays E G C) (s : P ⊆ G) : Pays E P C :=
  fun _ i => h _ (s i)

omit [DecidableEq α] [DecidableEq β] in
theorem Pays.mono (h : Pays E G C) (s : C ⊆ D) : Pays E G D := by
  intro e i
  obtain ⟨x,u,v⟩ := h e i
  exact ⟨x,u,s v⟩

omit [DecidableEq α] [DecidableEq β] in
theorem Strong.mono (h : Strong E G d) (s : d ≤ t) : Strong E G t := by
  obtain ⟨P,i,p,C,c,w⟩ := h
  exact ⟨P,i,p,C,c,by omega⟩

omit [DecidableEq β] in
theorem Weak.mono (h : Weak E G d) (s : d ≤ t) : Weak E G t := by
  obtain ⟨P,C,p,w⟩ := h
  exact ⟨P,C,p,by omega⟩

omit [DecidableEq β] in
theorem Strong.weak (h : Strong E G d) : Weak E G d := by
  obtain ⟨P,i,p,C,c,w⟩ := h
  exact ⟨P,C,⟨i,p,c.sub sdiff_subset⟩,w⟩

/-- One oriented choice of roots. Its matching stays off the opposite roots V. -/
structure Frame (E : α → Finset β) (G : Finset α) (A U V : Finset β)
    (P : Finset α) : Prop where
  rows : P ⊆ G
  mat : Match E P
  price : (A \ U).card ≤ P.card
  avoids : ∀ e ∈ P, ∀ x ∈ E e, x ∉ V
  used : ∀ e ∈ P, (E e).Nonempty
  split : ∀ e ∈ G, e ∉ P → Hit E (A \ U) e ∨ e ∈ zone E G U

def Routed (E : α → Finset β) (G : Finset α) (A U V : Finset β) : Prop :=
  ∃ P, Frame E G A U V P

end Sauer.Roots
