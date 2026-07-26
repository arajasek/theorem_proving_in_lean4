open Classical

variable (p q r : Prop)

example : (p → q ∨ r) → ((p → q) ∨ (p → r)) := fun hpqr => byCases 
  (fun hp: p => Or.elim (hpqr hp) (fun hq: q => Or.intro_left (p -> r) (fun hp': p => hq)) (fun hr: r => Or.intro_right (p -> q) (fun hp': p => hr))) 
  (fun hnp: ¬p => Or.intro_left (p -> r) (fun hp: p => False.elim (hnp hp)))

example : ¬(p ∧ q) → ¬p ∨ ¬q := fun hnpaq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpaq (And.intro hp hq)))
    (fun hnq: ¬q => Or.intro_right (p -> False) hnq))
  (fun hnp: ¬ p => Or.intro_left (q -> False) hnp)

example : ¬(p → q) → p ∧ ¬q := fun hnpq => byCases 
  (fun hp: p => byCases
    (fun hq: q => False.elim (hnpq (fun _ => hq)))
    (fun hnq: ¬q => And.intro hp hnq))
  (fun hnp : ¬p => False.elim (hnpq (fun h1 : p => False.elim (hnp h1))))
    
example : p ∨ ¬p := em p
example : (((p → q) → p) → p) := byCases 
  (fun hp: p => fun _ => hp)
  (fun hnp: ¬p => fun h => h fun hp => False.elim (hnp hp))
