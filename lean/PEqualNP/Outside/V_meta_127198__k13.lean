import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127198__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end
def A:=0xaaaaaaaaaaaaaaaa
def C:=0xf0f0f0f0f0f0f0f0
def D:=0xffff0000ffff0000
def E:=0xcccccccccccccccc
def F:=0xff00ff00ff00ff00
def G:=0xffffffff00000000
def H:=0xf0f0f0f00000000
def I:=0xcc00cc00cc00cc00
def J:=0x22aa22aa22aa22aa
def K:=0xffffff00ffffff00
def M:=0xffff00000000
def N:=0xfffff0f0fffff0f0
def O:=0xf000f000f000f0
def P:=0xcc00cc00cc00cc
def Q:=0xffff0f0fffff0000
def R:=0xc0c0c0c0c0c0c0c
def S:=0xfff0fff0fff0fff0
def U:=0xf000f000f000f000
def W:=0xffffcc00ffffcc00
def X:=0x4444444444444444
def Y:=0xfcfcfcfcfcfcfcfc
def Z:=0xf0f00000000
def Aa:=0xf0fcf0fcf0fcf0fc
def Ab:=0xf000f000f000f00
def Ac:=0x3333000033330000
def Ad:=0xfc00fc00fc00fc
def Ae:=0x3333330033333300
def Af:=0xff33ff00ff33ff00
def Ag:=0xff000000ff0000
def Ah:=0xcc0ccc0ccc0ccc0c
def Ai:=0xff00f000ff00f0
def Aj:=0x33ff000033ff0000
def Ak:=0xf0f00000f0f0000
def Al:=0xffffccccffffcccc
def Am:=0xf0f00000f0f0
def An:=0x5500550055005500
def Ao:=0xffaaffaaffaaffaa
def Ap:=0xccfcccfcccfcccfc
def Aq:=0xffffaaaaffffaaaa
def Ar:=0xff0fff0fff00ff00
def As:=0xfafafafafafafafa
def At:=0xc0c0c0c0c0c0c0c0
def Au:=0x404040404040404
def Av:=0x33ff33ff00000000
def Aw:=0xcccccc00cccccc00
def Ax:=0x3300330033003300
def Ay:=0xf0f0f000f0f0f00
def Az:=0xaaaa0000aaaa
def AA:=0xf0f0fffff0f0f0f0
def AB:=0xf030f030f030f030
def AC:=0xf3f3f0f0f3f3f0f0
def AD:=0xff000000ff00
def AE:=0xfc00fc00fc00fc00
def AF:=0x30f030f030f030f0
def AG:=0xf0f0f000f0f0f000
def AH:=0xff00f000ff00f000
def AI:=0xfffff000fffff000
def AJ:=0xf4f4f4f4f4f4f4f4
def AK:=0xfcf0fcf0fcf0fcf0
def AL:=0x3333303033333030
def AM:=0x5555000055550000
def AN:=0x3030303030303030
def AO:=0xcf0fcf0fcc00cc00
def AP:=0xffff00f0ffff00f0
def AQ:=0xff000000ff000000
def AR:=0xff0fff0f00000000
def AS:=0xeeaaeeaaeeaaeeaa
def AT:=0xff0fff00ff0fff00
def AU:=0x22aa000022aa
def AV:=0x5555505055555050
def AW:=0xffff0f0f00000000
def AX:=0xf0f00000f0f00000
def AY:=0xffccffccffccffcc
def AZ:=0xfff0f0f0fff0f0f0
def A0:=0xff00ff00ff00ff0
def A1:=0x33ff00000000
def A2:=0xffaa0000ffaa
def A3:=0x30fc30fc30fc30fc
def A4:=0x33ff030f33ff0000
def A5:=0xaaaaffaaaaaaffaa
def A6:=0xf000f000ff00ff00
def A7:=0xfafa0000fafa
def A8:=0xf030f000f030f00
def A9:=0xcc00cf0fcc00cc00
def Ba:=0xf0f0ffff00000000
def Bb:=0x22aa000022aa0000
def Bc:=0x33ff30f033ff30f0
def Bd:=0xccc0ccc0ccc0ccc0
def Be:=0xf030f000f030f000
def Bf:=0x5050505050505050
def Bg:=0xaeaeaeaeaeaeaeae
def Bh:=0xcccc0000cccc0000
def Bi:=0xcfcfcccccfcfcccc
def Bj:=0xf0f0f3fff0f0f0f0
def Bk:=0xf0f0c0c0f0f0c0c
def Bl:=0xaaaaa0a0aaaaa0a0
def Bm:=0xc0ccc0ccc0ccc0cc
def Bn:=0xf0fff0f0f0fff0f0
def Bo:=0xffaaf0a0ffaaf0a0
def Bp:=0xaa00aa00aa00aa
def Bq:=0xccccc0c0ccccc0c0
def Br:=0xcfcfcfcfcccccccc
def Bs:=0xfffffafafffffafa
def Bt:=0xa0a0a0a0a0a0a0a
def Bu:=0x3c3c3c3c3c3c3c3c
def Bv:=0xccccffff00000000
def Bw:=0xffffff0fffff0000
def Bx:=0x33f300f033f300f0
def By:=0xcccc0000cccc
def Bz:=0xcc00fc00cc00fc
def BA:=0xcc00ff00cc00ff00
def BB:=0xff00cc00ff00cc
def BC:=0xa0a0a0a0a0a0a0a0
def BD:=0xaaaaaa00aaaaaa00
def BE:=0xf3f3f3f0f3f3f3f0
def BF:=0xff00ffff00000000
def BG:=0xff33cc00ff33cc00
def BH:=0xfff0ff00fff0ff00
def BI:=0xffff0f00ffff0f00
def BJ:=0xfff0f0f00ff0000
def BK:=0x3f003f003f003f00
def BL:=0xaaaa0000aaaa0000
def BM:=0xaaaa0a0aaaaa0000
def BN:=0xf3f3f300f3f3f300
def BO:=0xf5f5f0f0f5f5f0f0
def BP:=0xff330000ff330000
def BQ:=0xff33f030ff33f030
def BR:=0xfffffc00fffffc00
def BS:=0xff000f00ff0000
def BT:=0xfff0fff00000000
def BU:=0x30f033ff30f030f0
def BV:=0x8888888888888888
def BW:=0xa0a0aaaaa0a0a0a0
def BX:=0xaa00aa00aa00aa00
def BY:=0xaafaaafaaafaaafa
def BZ:=0xc0c0c0f0c0c0c0f0
def B0:=0xcc00ffffcc00cc00
def B1:=0xf0ff0f00f0ff0f0
def B2:=0xfff00000fff0000
def B3:=0xcc00ffff00000000
def B4:=0xcf00cf00cf00cf00
def B5:=0xf0f0fafaf0f0fafa
def B6:=0xff00fff0ff00fff0
def B7:=0xff30ff30ff30ff30
def B8:=0xffff00ccffff00cc
def B9:=0xfcfc0000fcfc
def Ca:=0x3f3f3f3f00000000
def Cb:=0xcc0ccc00cc0ccc00
def Cc:=0xcc0ccc0ccc00cc00
def Cd:=0xccccfcfcccccfcfc
def Ce:=0xf300f300f300f300
def Cf:=0xf3f0f3f0f3f0f3f0
def Cg:=0xfcfcf0f0fcfcf0f0
def Ch:=0xffaa0000ffaa0000
def Ci:=0xffff0c0cffff0c0c
def Cj:=0xfff00000000
def Ck:=0xfff00000fff0
def Cl:=0xc000c000c000c
def Cm:=0xcccccc00cccccc
def Cn:=0xc0ccccc0c0ccccc
def Co:=0xcfc0cfc0cfc0cfc
def Cp:=0x3303330033033300
def Cq:=0x8c8c8c8c8c8c8c8c
def Cr:=0xcccc0c0ccccc0c0c
def Cs:=0xccf0ccf0ccf0ccf0
def Ct:=0xccffccccccffcccc
def Cu:=0xcfcfcfcf00000000
def Cv:=0xf0f0fff0f0f0fff0
def Cw:=0xf0fff000f0fff000
def Cx:=0xf3fff0f0f3fff0f0
def Cy:=0xfcfcfc00fcfcfc00
def Cz:=0xff0cff0cff0cff0c
def CA:=0xff33ff03ff33ff00
def CB:=0xffaaff00ffaaff00
def CC:=0xfc00f000fc00f0
def CD:=0xccc0ccc0ccc0ccc
def CE:=0xfff0f000fff0f00
def CF:=0x3f3f0f0f33330000
def CG:=0x5550555055505550
def CH:=0xaaffa0f0aaffa0f0
def CI:=0xc0f0c0f0c0f0c0f0
def CJ:=0xf333f000f333f000
def CK:=0xffaafaaaffaafaaa
def CL:=0xffffcc0cffffcc0c
def CM:=0xffffcf0fffffcc00
def CN:=0xccf0fc00ccf0fc
def CO:=0x30f030f00000000
def CP:=0x3330333033303330
def CQ:=0x33cc33cc33cc33cc
def CR:=0x3f3f3f003f3f3f00
def CS:=0xaaaafafaaaaafafa
def CT:=0xc0c0c0c0cccccccc
def CU:=0xf0f00000ffff0000
def CV:=0xf5f0f5f0f5f0f5f0
def CW:=0xff0f0000ff0f0000
def CX:=0xff0fcc0cff0fcc0c
def CY:=0xff0ff000ff0ff000
def CZ:=0xfffaf0f0fffaf0f0
def C0:=0xffff4444ffff4444
def C1:=0xfffffff0fffffff0
def C2:=0x44004400440044
def C3:=0xf300f000f300f0
def C4:=0xc0c0f0f00000000
def C5:=0xf0fffff00000000
def C6:=0x3303330333003300
def C7:=0x3333030333330000
def C8:=0x33f333f033f333f0
def C9:=0xaaffaafaaaffaafa
def Da:=0xcccceeeecccceeee
def Db:=0xcf0fcf0f00000000
def Dc:=0xf0f00f0ff0f00000
def Dd:=0xf400f400f400f400
def De:=0xff000f00ff000f00
def Df:=0xff00cc00ff00cc00
def Dg:=0xffaaaaaaffaaaaaa
def Dh:=0xffff5050ffff5050
def Di:=0xffffc0c0ffffc0c0
def Dj:=0xa0a00000a0a
def Dk:=0x22aa00000000
def Dl:=0xccfc0000ccfc
def Dm:=0xff0f00000000
def Dn:=0xc0c0c000c0c0c
def Do:=0xf00fff00f000f0
def Dp:=0xffff0000ffff00
def Dq:=0xc000c000c000c00
def Dr:=0xf0c0f0c0f0c0f0c
def Ds:=0x2222222222222222
def Dt:=0x22aa22aa00000000
def Du:=0x33f330f033f330f0
def Dv:=0xc4c4c4c4c4c4c4c4
def Dw:=0xcccc4444cccc4444
def Dx:=0xf0f000f0f0f000f0
def Dy:=0xf0f00f0f00000000
def Dz:=0xfafa0000fafa0000
def DA:=0xfafaf0f0fafaf0f0
def DB:=0xfcfcccccfcfccccc
def DC:=0xff33ff30ff33ff30
def DD:=0xffc0ffc0ffc0ffc0
def DE:=0xfffcfffcfffcfffc
def DF:=0xffff030fffff0000
def DG:=0xffff3300ffff3300
def DH:=0xffffcf0fffff0000
def DI:=0xcf0f0000cc00
def DJ:=0xf0fc0000f0fc
def DK:=0x40c0c00040c0c
def DL:=0xf0ffff00f000f0
def DM:=0xff0f0f00ff0000
def DN:=0xc000f0f0c000c00
def DO:=0xf00ff000f00ff00
def DP:=0xfcf0fcf00cc00cc
def DQ:=0xfff00f00fff00f0
def DR:=0x22aa000022aa22aa
def DS:=0x22aa020a22aa0000
def DT:=0x3333333033333330
def DU:=0x33ff00f033ff00f0
def DV:=0x3fff0f0f33ff0000
def DW:=0xa0a0a0a0aaaaaaaa
def DX:=0xa2aaa2aaa2aaa2aa
def DY:=0xcc00cc0ccc00cc0c
def DZ:=0xcccc0c0ccccc0000
def D0:=0xcfcf0f0fcccc0000
def D1:=0xdd55ffff00000000
def D2:=0xf0f0fcfcf0f0fcfc
def D3:=0xf0fcf000f0fcf000
def D4:=0xf0ff0000f0ff0000
def D5:=0xff000f00ff000000
def D6:=0xff00ff0fff00f000
def D7:=0xfff000f0fff000f0
def D8:=0xffff0404ffff0404
def D9:=0xffff0a0affff0a0a
def Ea:=0xfffff000ffffff00
def Eb:=0xfffffcf0fffffcf0
def Ec:=0x30f00000000
def Ed:=0xa0a00000aaaa
def Ee:=0xf4f40000f4f4
def Ef:=0xf00f0000f00f0
def Eg:=0xcf00cc00cf00cc
def Eh:=0xcf00cf00cc00cc
def Ei:=0xf0ffff00000000
def Ej:=0xffffff00000000
def Ek:=0x3030f0f00000000
def El:=0x3ff03ff00000000
def Em:=0x500ff000500ff00
def En:=0xc0c04040c0c0404
def Eo:=0xfcf0fff00000000
def Ep:=0x22aa20a022aa22aa
def Eq:=0x33f3000033f30000
def Er:=0x33ff00cc33ff00cc
def Es:=0x4404440444044404
def Et:=0x5555005055550050
def Eu:=0xa0f0a0f0a0f0a0f0
def Ev:=0xaaaa8800aaaa8800
def Ew:=0xaaaaa0a0aaaaaaaa
def Ex:=0xafafaaaaafafaaaa
def Ey:=0xc0c0f0f0c0c0f0f0
def Ez:=0xc0fcc0fcc0fcc0fc
def EA:=0xcc00fc00cc00fc00
def EB:=0xcc00fc00cc00ff00
def EC:=0xcccc00cccccc00cc
def ED:=0xcccc0404cccc0404
def EE:=0xcccc0f0fcccc0000
def EF:=0xcf0fcc00cf0fcc00
def EG:=0xf000f0f0f000f0f0
def EH:=0xf000ff00f000ff00
def EI:=0xf000ff0ff000f000
def EJ:=0xf0f05050f0f05050
def EK:=0xf0f0f2faf0f0f0f0
def EL:=0xf0fcf0ccf0fcf0cc
def EM:=0xf333f000ff33ff00
def EN:=0xf4f0f4f0f4f0f4f0
def EO:=0xfbfbf0f0fbfbf0f0
def EP:=0xff00fa00ff00fa00
def EQ:=0xff00ff0f00000000
def ER:=0xff0fff0cff0fff0c
def ES:=0xff0ffff0ff0ffff0
def ET:=0xfff3fff0fff3fff0
def EU:=0xffffa0f0ffffa0f0
def EV:=0xfffffcfcfffffcfc
def EW:=0xf0000000f0
def EX:=0xc0c00000c0c
def EY:=0x20a0000022aa
def EZ:=0x444400004444
def E0:=0x44cccc0044cccc
def E1:=0xc000f000c000f0
def E2:=0xcc0ccc00cc0ccc
def E3:=0xccc0cc00ccc0cc
def E4:=0xccffff00000000
def E5:=0xf0f0f000f0f0f0
def E6:=0xf400f400f400f4
def E7:=0xff00fc00ff00fc
def E8:=0x4040c0c04040c0c
def E9:=0x505000005050000
def Fa:=0xa0a0a0a00000000
def Fb:=0xcff0c0c0cff0c0c
def Fc:=0xf000f0f00000000
def Fd:=0xf030f030f030f00
def Fe:=0xf0f0a0a0f0f0a0a
def Ff:=0xf0f0c000f0f0c00
def Fg:=0xfcf00cc0fcf00cc
def Fh:=0xfcf0fcf00000000
def Fi:=0xfff000000ff0000
def Fj:=0xfff0ccc0fff0ccc
def Fk:=0xfff0ff00fff0ff0
def Fl:=0x20a020a022aa22aa
def Fm:=0x22aa20a022aa20a0
def Fn:=0x3300ff003300ff00
def Fo:=0x3333300033333000
def Fp:=0x3333ffff00000000
def Fq:=0x3f303f303f303f30
def Fr:=0x3f330f003f330f00
def Fs:=0x3f3f00003f3f0000
def Ft:=0x3f3f0c0c3f3f0c0c
def Fu:=0x4040404040404040
def Fv:=0x4444040444440404
def Fw:=0x5500ff005500ff00
def Fx:=0xa0a0aaaaa0a0aaaa
def Fy:=0xaaa8aaa8aaa8aaa8
def Fz:=0xaaaa0a0aaaaa0a0a
def FA:=0xaaaaaa0aaaaaaa0a
def FB:=0xaaffaaaaaaffaaaa
def FC:=0xc0ffc0c0c0ffc0c0
def FD:=0xcc00cf00cc00cf00
def FE:=0xccccc4c4ccccc4c4
def FF:=0xccccffffcccccccc
def FG:=0xcf00cf00cc00cc00
def FH:=0xcfcccfcccfcccfcc
def FI:=0xf000fffff000f000
def FJ:=0xf0f0c0c0f0f0c0c0
def FK:=0xf0ffc0ccf0ffc0cc
def FL:=0xf0fff0fcf0fff0fc
def FM:=0xf2faf0f0f2faf0f0
def FN:=0xf300f000f300f000
def FO:=0xf3f30000f3f30000
def FP:=0xf3f3c0c0f3f3c0c0
def FQ:=0xfaaafaaafaaafaaa
def FR:=0xfcfcf4f4fcfcf4f4
def FT:=0xff0fff0ff000f000
def FU:=0xff0fff0ffc00fc00
def FV:=0xff330f03ff330000
def FW:=0xfff3f0f0fff3f0f0
def FX:=0xfff3ff00fff3ff00
def FY:=0xffff0044ffff0044
def FZ:=0xffff3030ffff3030
def F0:=0xffff30f0ffff30f0
def F1:=0xffffccfcffffccfc
def F3:=0xffffcfcfffff0000
def F4:=0x20a0000020a
def F5:=0x3ff00000000
def F6:=0x3c3c00003c3c
def F7:=0xcc000000cc00
def F8:=0xfaaa0000faaa
def F9:=0xf0000000f0000
def Ga:=0xf0f00000f0f00
def Gb:=0x44044400440444
def Gc:=0x55005000550050
def Gd:=0x8800aa008800aa
def Ge:=0xaa0a0a00aa0000
def Gf:=0xc000c000c000c0
def Gg:=0xc0f0f000c0f0f0
def Gh:=0xcc000c00cc000c
def Gi:=0xcc00c000cc00c0
def Gj:=0xcf000f00cc0000
def Gk:=0xf000fc00f000fc
def Gl:=0xf0aafa00f0aafa
def Gm:=0xf0ccfc00f0ccfc
def Gn:=0xf4f4f400f4f4f4
def Go:=0xf500f000f500f0
def Gp:=0xfa00f000fa00f0
def Gq:=0xfafafa00fafafa
def Gr:=0xfc00cc00fc00cc
def Gs:=0xff00c000ff00c0
def Gt:=0xff00fa00ff00fa
def Gu:=0x20a020a020a020a
def Gv:=0x300030003000300
def Gw:=0x3ff000003ff0000
def Gx:=0x3ff030f03ff0000
def Gy:=0x400ff000400ff00
def Gz:=0x404f4f40404f4f4
def GA:=0x444044404440444
def GB:=0x500050005000500
def GC:=0x808080808080808
def GD:=0xa0a0f0a0a0a0f0a
def GE:=0xc000f0f00000000
def GF:=0xc0c0f0f0c0c0c00
def GG:=0xc0cc0c00c0cc0c0
def GH:=0xccc0ccc00cc00cc
def GI:=0xccc0fff00000000
def GJ:=0xcf00cf00cf00cf0
def GK:=0xd050f0f00000000
def GL:=0xfcf0fcc0fcf0fcc
def GM:=0x20a020a020a020a0
def GN:=0x20a022aa20a020a0
def GO:=0x22aa2aaa22aa2aaa
def GP:=0x22fa00f022fa00f0
def GQ:=0x2aaa2aaa2aaa2aaa
def GR:=0x2faf0f0f22aa0000
def GS:=0x3030f0f03030f0f0
def GT:=0x3333cccc3333cccc
def GU:=0x33f033f033f033f0
def GV:=0x33f333ff00000000
def GW:=0x33fc33fc33fc33fc
def GX:=0x33ff330f33ff0000
def GY:=0x3f333f003f333f00
def GZ:=0x4400440044004400
def G0:=0x4400ff004400ff00
def G1:=0x4444000044440000
def G2:=0x44444c4c44444c4c
def G4:=0x5454545454545454
def G5:=0x5500500055005000
def G6:=0x8888aaaa8888aaaa
def G7:=0xa0a0a2a2a0a0a2a2
def G8:=0xa0a0a2aaa0a0a0a0
def G9:=0xa0a8a0a8a0a8a0a8
def Ha:=0xa0a8a0aaa0a8a0aa
def Hb:=0xa2a2a0a0a2a2a0a0
def Hc:=0xaa00aaaaaa00aaaa
def Hd:=0xaa22aa00aa22aa00
def He:=0xaaa0aaa0aaa0aaa0
def Hf:=0xaaaa00a0aaaa00a0
def Hg:=0xaaaa0a00aaaa0a00
def Hh:=0xaaaaaaaa00000000
def Hi:=0xaaaaf0f0aaaaf0f0
def Hj:=0xaaaeaeaeaaaeaeae
def Hk:=0xb0b0b0b0b0b0b0b0
def Hl:=0xbbbb0000bbbb0000
def Hm:=0xc000c000c000c000
def Hn:=0xc0c00c0cc0c00c0c
def Ho:=0xc0c0c0ccc0c0c0cc
def Hp:=0xc0c0ccccc0c0cccc
def Hq:=0xc0ccc0c0c0ccc0c0
def Hr:=0xcc00c000cc00c000
def Hs:=0xcc00ccc0cc00cccc
def Ht:=0xcc00cccccc00cccc
def Hu:=0xcc00cf0f00000000
def Hv:=0xcc00fcf0cc00fcf0
def Hw:=0xcc0cccc0cc0cccc0
def Hx:=0xcc0cff0fcc00ff00
def Hy:=0xccccccc0ccccccc0
def Hz:=0xccccffccccccffcc
def HA:=0xccccffffcccccc00
def HB:=0xccfc00f0ccfc00f0
def HC:=0xccffc0f0ccffc0f0
def HD:=0xccffcc00ccffcc00
def HE:=0xcfcfcf00cfcfcf00
def HF:=0xcfcfcf0fcccccc00
def HG:=0xeeeeeeeeeeeeeeee
def HH:=0xf000f030f000f030
def HI:=0xf000f0fcf000f0fc
def HJ:=0xf000ffff00000000
def HK:=0xf030f000ff33ff00
def HL:=0xf0c0f0c0f0c0f0c0
def HM:=0xf0f03030f0f03030
def HN:=0xf0f0fffff0f0f000
def HO:=0xf0fc0000f0fc0000
def HP:=0xf0fc00ccf0fc00cc
def HQ:=0xf0ff000ff0ff0000
def HR:=0xf333f300f333f300
def HS:=0xf500f500f500f500
def HT:=0xfa00fa00fa00fa00
def HU:=0xfafaaaaafafaaaaa
def HV:=0xfbfb0000fbfb0000
def HW:=0xfcccfcccfcccfccc
def HX:=0xfcf0fff0fcf0fff0
def HY:=0xfcfc00fcfcfc00fc
def HZ:=0xfcfcfcf0fcfcfcf0
def H0:=0xff003300ff003300
def H1:=0xff005500ff005500
def H2:=0xff00ff0aff00ff0a
def H3:=0xff00ffccff00ffcc
def H4:=0xff040404ff040404
def H5:=0xff0f0f0fff000000
def H6:=0xff3f0f0fff330000
def H7:=0xff3fff0fff33ff00
def H8:=0xffccccccffcccccc
def H9:=0xffccff00ffccff00
def Ia:=0xfff00000fff00000
def Ib:=0xfff0fcf0fff0fcf0
def Ic:=0xfff0ffc0fff0ffc0
def Id:=0xfff3fcf0fff3fcf0
def Ie:=0xfffafafafffafafa
def If:=0xffff00aaffff00aa
def Ig:=0xffff0808ffff0808
def Ih:=0xffff0ff0ffff0ff0
def Ii:=0xffffa0a0ffffa0a0
def Ij:=0xffffaafaffffaafa
def Ik:=0xffffccc0ffffccc0
def Il:=0xfffff030fffff030
def Im:=0xffffffffcc00cc00
def In:=0xffffffffffff0000
def Io:=[A,E,C,F,D]
def Ip:=[C,F,D,G]
def Iq:=A::E::Ip
def Ir:=[C,F,D]
def Is:=[A,E,C,F]
def It:=E::Ir
def Iu:=[E,C,D,G]
def Iv:=A::Ir
def Iw:=[E,C,F,D,Q]
def Ix:=[A,E,C,D]
def Iy:=[C,F,D,N,G]
def Iz:=[A,E,C,F,S,D]
def IA:=[A,E,C,F,S,D,G]
def IB:=[C,Y,F,D,G]
def IC:=E::Ip
def ID:=[C,F,D,K,G]
def IE:=[E,C,F,D,N]
def IF:=[A,E,C,F,G]
def IG:=[A,E,Aa,F,D]
def IH:=[A,E,C,F,K]
def II:=[A,E,C,F,Q]
def IJ:=[C,Af,D,G]
def IK:=H::Io
def IL:=[C,F,D,Al,G]
def IM:=[E,C,F,W]
def IN:=A::Iu
def IP:=[A,I,C,D,G]
def IQ:=[C,F,D,Aq]
def IR:=[E,C,F,N,G]
def IS:=[A,E,F,D]
def IT:=[A,I,E,C,D]
def IU:=[A,E,C,F,D,AW]
def IV:=[A,E,C,Aa,F,D,G]
def IW:=A::Ip
def IX:=[C,Y,F,D]
def IY:=[F,S,D,G]
def IZ:=[F,D,G]
def I0:=[E,C,F,AR,D]
def I1:=[E,C,F]
def I2:=[C,F,W,G]
def I3:=[C,F,K,G]
def I4:=[C,As,F,D]
def I5:=[E,C,AA,F,D]
def I6:=[E,C,F,D,K]
def I7:=[C,Af,D]
def I8:=[F,D,N]
def I9:=A::Ah::Ir
def Ja:=[E,C,F,Ar,D]
def Jb:=[A,C,AJ,F,D]
def Jc:=A::E::Iy
def Jd:=[An,A,C,D]
def Je:=[A,I,C,D]
def Jf:=[C,D,K,G]
def Jg:=[C,D,G]
def Jh:=A::I::Ir
def Ji:=A::I::Iu
def Jj:=[A,I,E,C,K]
def Jk:=A::E::U::Ip
def Jl:=[E,C,D]
def Jm:=[C,Ao,D]
def Jn:=J::It
def Jo:=[A,E,C,AE,D]
def Jp:=A::I::It
def Jq:=A::Ah::Ip
def Jr:=[A,E,C,F,N]
def Js:=[C,F,AT,D,G]
def Jt:=A::E::AO::Ir
def Ju:=A::Ap::Ip
def Jv:=[E,C,F,D,Al]
def Jw:=A::Iw
def Jx:=[A,E,C,AE,D,G]
def Jy:=[A,E,C,F,AI,G]
def Jz:=A::E::I3
def JA:=[F,D,N,G]
def JB:=A::I::IC
def JC:=A::E::ID
def JD:=[E,C,Ba,F,D]
def JE:=[E,C,F,BF,D]
def JF:=[E,C,F,N,K,G]
def JG:=A::E::I7
def JH:=[E,C,F,D,AP,G]
def JI:=A::E::I2
def JJ:=[C,Y,D,G]
def JK:=[A,E,C,F,Ao,D]
def JL:=[E,C,AA,F,K]
def JM:=[E,C,F,Q,Al]
def JN:=A::Ap::Ir
def JO:=E::Bv::Ir
def JP:=[C,F,Q]
def JQ:=[E,C,Ar,D]
def JR:=A::E::I4
def JS:=X::Iv
def JT:=A::I::Ip
def JU:=A::E::IX
def JV:=A::E::IB
def JW:=C::IY
def JX:=[E,U,C,D]
def JY:=[A,E,C]
def JZ:=[C,F,D,Q]
def J0:=[A,I,E,C,F,D]
def J1:=A::E::AX::Ir
def J2:=[F,Aq,N]
def J3:=[E,C,K,G]
def J4:=[C,AH,D]
def J5:=A::E::IQ
def J6:=J::Jl
def J7:=A::IM
def J8:=[E,C,F,D,Bw]
def J9:=[A,E,AB,F,D]
def Ka:=E::U::Jg
def Kb:=A::E::IJ
def Kc:=[E,C,Bn,F,D,G]
def Kd:=A::E::IL
def Ke:=[C,F,K]
def Kf:=[C,F,S,D]
def Kg:=[E,C,K]
def Kh:=A::IE
def Ki:=A::I8
def Kj:=A::E::U::Ir
def Kk:=[E,C,AK,F,D]
def Kl:=[AJ,F,D]
def Km:=[F,AZ,D]
def Kn:=[A,E,C,F,AT,D]
def Ko:=A::E::Jm
def Kp:=A::E::IZ
def Kq:=E::Cu::Ir
def Kr:=A::Aw::Ip
def Ks:=A::At::IC
def Kt:=[C,F,AY,D,G]
def Ku:=[A,E,C,Aa,D,G]
def Kv:=AC::IZ
def Kw:=[E,C,Ba,F,K]
def Kx:=Aa::IZ
def Ky:=[E,C,F,D,C1,G]
def Kz:=[A,E,C,F,B6,D,G]
def KA:=[Aa,F,D]
def KB:=[C,S,D,G]
def KC:=[H,A,E,Br,C,F,D]
def KD:=[E,C,AC,F,D,G]
def KE:=[A,C,D]
def KF:=[A,E,C,F,AP]
def KG:=C::I8
def KH:=J::IC
def KI:=A::I::I1
def KJ:=Ap::Jg
def KK:=[E,C,D,N,G]
def KL:=Ae::IW
def KM:=[E,C,F,D,W,G]
def KN:=[C,F,Af,D,G]
def KO:=[A,E,C,F,Aq]
def KP:=E::AX::Ip
def KQ:=[C,F,D,Bs]
def KR:=[E,C,F,G]
def KS:=[A,E,Af,D]
def KT:=[A,E,Aa,F,D,Q]
def KU:=[A,E,C,F,AI]
def KV:=[E,C,D,Al,G]
def KW:=[As,F,D]
def KX:=J::I1
def KY:=E::JP
def KZ:=J::Iu
def K0:=[C,AC,F,D]
def K1:=A::IR
def K2:=E::Jf
def K3:=E::Iy
def K4:=[A,F,D]
def K5:=[C,D,AP,G]
def K6:=[A,E,C,F,BQ,D]
def K7:=Av::Io
def K8:=[C,F,AY,D]
def K9:=[E,C,AT,D,G]
def La:=A::E::J4
def Lb:=A::Kg
def Lc:=A::I::I7
def Ld:=A::I0
def Le:=A::E::JA
def Lf:=[C,AC,F,K,G]
def Lg:=H::A::Ja
def Lh:=A::E::AG::Ip
def Li:=A::E::AB::Ip
def Lj:=[C,F,BQ,D,G]
def Lk:=[E,AX,C,F,N,G]
def Ll:=[A,I,C,K]
def Lm:=AO::Ir
def Ln:=A::Ah::It
def Lo:=H::Ae::Iv
def Lp:=BE::IZ
def Lq:=Ad::IN
def Lr:=A::At::It
def Ls:=H::Ac::Io
def Lt:=[A,E,A6,C,F,D]
def Lu:=[E,C,AK,F,D,G]
def Lv:=[A,E,C,BH,D]
def Lw:=A::I6
def Lx:=R::Iv
def Ly:=[C,AQ,F,D]
def Lz:=E::Ke
def LA:=[C,F,D,Ci,G]
def LB:=A::E::C::KA
def LC:=[A,E,C,F,B7,D,G]
def LD:=[BO,F,D]
def LE:=[C,W,G]
def LF:=[A,E,Bj,F,W]
def LG:=[A,E,C,F,D,BI,G]
def LH:=[A,E,AX,C,F]
def LI:=[AH,D,N]
def LJ:=[F,D,Q]
def LK:=[H,A,E,CU,C,F,D]
def LL:=As::I8
def LM:=[H,A,E,Aa,D]
def LO:=[E,A6,C,D]
def LP:=[A,E,C,F,BI]
def LQ:=A::I::IM
def LR:=A::I::IX
def LS:=[A,E,Aa,F,D,AW]
def LT:=H::Ix
def LU:=BJ::Io
def LV:=Ac::II
def LW:=A::I::JJ
def LX:=A::E::KB
def LY:=H::A::Jv
def LZ:=AN::Iq
def L0:=[J,E,C,G]
def L1:=[C,Ar,D]
def L2:=[E,C,F,D,AW]
def L3:=[F,D,K,G]
def L4:=[A,E,C,Cv,F,D]
def L5:=[E,C,D,K]
def L6:=A::Jm
def L7:=A::Bg::Ir
def L8:=J::Aj::I1
def L9:=A::A9::I1
def Ma:=E::AS::Ir
def Mb:=[E,C,F,Q,N]
def Mc:=A::JX
def Md:=[A,E,C,Ce,F,D]
def Me:=[A,E,C,AE,F,D]
def Mf:=[A,E,C,F,Cz,D]
def Mg:=[A,E,C,F,B7,D]
def Mh:=[A,E,C,F,DD,D]
def Mi:=H::IG
def Mj:=A::Aw::Ir
def Mk:=E::Br::Ir
def Ml:=Ae::A::IJ
def Mm:=E::Js
def Mn:=C::AK::IZ
def Mo:=[A,E,C,AH,F,D]
def Mp:=[E,C,F,Al,G]
def Mq:=[C,AE,Y,D,G]
def Mr:=Aj::Is
def Ms:=Ag::Is
def Mt:=Ax::Iv
def Mu:=A::E::B4::Ir
def Mv:=[E,C,AI,G]
def Mw:=Cd::Ip
def Mx:=A::E::D0::Ir
def My:=[E,C,AR,D]
def Mz:=Bn::IZ
def MA:=Ap::Ip
def MB:=[C,F,D,EV,G]
def MC:=Ab::Iq
def MD:=A::E::Bi::Ip
def ME:=Ac::Iq
def MF:=[A,E,EJ,F,D]
def MG:=[A,E,Be,Af,D]
def MH:=[A,E,C,AE,BR]
def MI:=[A,E,U,C,F]
def MJ:=[A,E,U,F,S,D]
def MK:=[H,A,E,Y,F,D]
def ML:=[H,A,E,U,F,D]
def MM:=[E,C,AH,D,N,G]
def MN:=[A,E,B5,F,D]
def MO:=O::Io
def MP:=[C,CK,D]
def MQ:=X::Jd
def MR:=A::E::C::Km
def MS:=[C,F,W]
def MT:=E::LE
def MU:=A::E::LJ
def MV:=[A,E,Aa,Ar,D]
def MW:=A::I::JP
def MX:=A::I::LE
def MY:=A::E::Kx
def MZ:=H::JG
def M0:=A::I5
def M1:=A::I::Jf
def M2:=A::I::J3
def M3:=A::IB
def M4:=A::I::IE
def M5:=A::E::K8
def M6:=A::E::IY
def M7:=[A,E,AB,C,F,D]
def M8:=A::I::K2
def M9:=A::E::U::KB
def Na:=A::E::Kt
def Nb:=[E,C,Y,F]
def Nc:=[A,E,AG,F,D]
def Nd:=[E,As,F,N]
def Ne:=[A,C,F,D,C0]
def Nf:=[A,E,C,D,Aq]
def Ng:=[A,E,C,D,Bs]
def Nh:=[A,C,F,D,D8]
def Ni:=[A,E,Aa,F,Q]
def Nj:=[A,E,Dy,C,F]
def Nk:=[C,Af,W,G]
def Nl:=[C,AK,Af,D,G]
def Nm:=[A,I,E,C,AI]
def Nn:=[F,AR,D]
def No:=[C,F,Af,D]
def Np:=[E,U,C,D,N,G]
def Nq:=[A,C,F]
def Nr:=[A,F,N]
def Ns:=An::Ix
def Nt:=Ab::Io
def Nu:=[A,Ah,C,F]
def Nv:=[A,Aw,C,F]
def Nw:=[E,C,D,Q]
def Nx:=[E,Dc,C,F]
def Ny:=Db::Ir
def Nz:=[E,C,Bj,F,W]
def NA:=[E,C,AA,F,W]
def NB:=[A,E,C,F,Al]
def NC:=Bu::IW
def ND:=[A,I,Ap,C,D]
def NE:=B1::IF
def NF:=CF::Io
def NG:=AG::Jg
def NH:=Ab::IN
def NI:=Ah::Jg
def NJ:=AN::Io
def NK:=Ca::Io
def NL:=Ax::Iq
def NM:=Ak::Iq
def NN:=[C,F,Ao,D]
def NO:=[C,B5,F,D]
def NP:=[AQ,F,N]
def NQ:=[Ao,D,N]
def NR:=R::Ki
def NS:=A::I4
def NT:=[DA,F,D]
def NU:=A::Ke
def NV:=[E,U,C,Ba,D]
def NW:=[E,U,C,AA,D]
def NX:=[E,A6,C,D,Q]
def NY:=[E,C,CY,D,G]
def NZ:=[E,C,Ar,D,Q]
def N0:=[C,AC,F,W,G]
def N1:=E::Kf
def N2:=H::IS
def N5:=A::Ka
def N6:=[C,F,D,Al]
def N7:=C::Kv
def N8:=A::JO
def N9:=A::JE
def Oa:=A::JD
def Ob:=O::Iq
def Oc:=R::Iq
def Od:=E::JW
def Oe:=E::ID
def Of:=[A,E,C,F,S]
def Og:=[A,E,C,F,S,D,Aq]
def Oh:=[A,E,C,S,D]
def Oi:=[A,I,C,Q]
def Oj:=J::AL::Ir
def Ok:=[C,F,G]
def Ol:=[H,A,E,U,D]
def Om:=A::A9::Ir
def On:=A::Aw::Ke
def Oo:=[C,F,BG,D]
def Op:=E::Br::L1
def Oq:=A::At::I1
def Or:=A::Bm::It
def Os:=A::Bd::It
def Ot:=[A,E,Aa,D,G]
def Ou:=C::BN::IZ
def Ov:=[C,F,BG,D,G]
def Ow:=A::Bd::Ip
def Ox:=[C,AA,F,K]
def Oy:=C::Cy::IZ
def Oz:=A::Bq::It
def OA:=A::BA::Iu
def OB:=[A,Ah,C,F,D,CL,G]
def OC:=Ae::A::ID
def OD:=C::Cg::IZ
def OE:=[C,F,DE,D,G]
def OF:=[E,C,D,N]
def OG:=[A,Aw,AG,F]
def OH:=[E,U,C,D,Q]
def OI:=[C,N,K,G]
def OJ:=[C,F,CX,D,G]
def OK:=[A,E,C,F,Cz,D,G]
def OL:=[A,E,C,F,D,DG,G]
def OM:=[A,E,C,F,Al,K,G]
def ON:=[A,E,C,F,BH,D,G]
def OO:=[A,E,C,F,D,FZ,G]
def OP:=[A,E,C,F,ER,D,G]
def OQ:=[A,E,C,AQ,F,K,G]
def OR:=A::E::C::Cv::IZ
def OS:=A::E::C::Cf::IZ
def OT:=[A,E,C,F,D,B8,G]
def OU:=Cn::Iv
def OV:=CS::It
def OW:=E::IQ
def OX:=AM::Io
def OY:=[A,E,C,HU,F,D]
def OZ:=[A,E,C,F,D,If]
def O0:=[A,E,C,F,D,D9]
def O1:=Am::Io
def O2:=A::Km
def O3:=[A,E,C,AQ]
def O4:=A5::Ir
def O5:=Dv::Ir
def O6:=Ai::Ix
def O7:=X::KE
def O8:=AV::Ix
def O9:=[C,As,Ao,D]
def Pa:=C::J2
def Pb:=A::E::I8
def Pc:=A::U::Ir
def Pd:=[C,F,D,K]
def Pe:=[J,E,C,CB]
def Pf:=AU::KX
def Pg:=J::IM
def Ph:=AS::MS
def Pi:=O::J6
def Pj:=Bb::KX
def Pk:=[C,AA,F]
def Pl:=A4::Is
def Pm:=[C,AA,K]
def Pn:=Av::Je
def Po:=Av::Iv
def Pp:=A::JQ
def Pq:=J::I::It
def Pr:=Aj::KI
def Ps:=A::I::JX
def Pt:=A::I::K8
def Pu:=[A,E,FI,C,F,AI]
def Pv:=[A,I,C,Y,D]
def Pw:=Ad::LT
def Px:=[Ak,A,E,C,F,AW]
def Py:=A::I::L1
def Pz:=A::I::JZ
def PA:=A::JM
def PB:=CN::Iq
def PC:=E::JJ
def PD:=E::K5
def PE:=Ae::IP
def PF:=H::A::LO
def PG:=[A,I,E,C,G]
def PH:=[C,Cg,F,D]
def PI:=A::I::K0
def PJ:=Ax::IW
def PK:=A::I::IJ
def PL:=A::I::KY
def PM:=[A,E,C,AE,BR,G]
def PN:=[Aj,A,E,AO,C,F]
def PO:=[A,E,C,AE,FU,D]
def PP:=A::K2
def PQ:=A::J3
def PR:=[C,Y,F,W,G]
def PS:=Aa::JA
def PT:=A::U::Ip
def PU:=Cs::Jg
def PV:=C::Kx
def PW:=C::Lp
def PX:=[C,F,D,F1,G]
def PY:=A::E::Lj
def PZ:=Ax::Io
def P0:=[A,E,U,C,F,D,AI]
def P1:=P::Iq
def P2:=A::I::L5
def P3:=[A,E,C,F,S,D,Al]
def P4:=Ay::Iq
def P5:=H::Lw
def P6:=C5::Io
def P7:=A::I::Iy
def P8:=A::Kq
def P9:=A::JF
def Qa:=Ct::Ip
def Qb:=AL::Iq
def Qc:=[A,E,C,Cg,F,D,G]
def Qd:=A::E::LA
def Qe:=A::I::IB
def Qf:=[H,A,CT,E,C,F,D]
def Qg:=BT::Io
def Qh:=[A,E,C,AH,F,D,G]
def Qi:=A::E::Mw
def Qj:=[A,E,C,F,S,D,Q]
def Qk:=C::Y::L3
def Q5:Nat:=10995706271387654296
def S3:LN:=[0,1,2]
def ZB:L N3:=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem QF:baseOK Q5 S3 ZB=true:=by decide+kernel
def ZD:L SliceD:=[]
theorem Wn:∀ s ∈ ZD, SliceProp true S3 Q5 s:=fun _ h => by cases h
def ADc:L (Nat×L N3):=[]
def Tw:Tabs:=(ADc.map (mkCut true ZD),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem AB3:TabsP true S3 Q5 Tw:=mkTabsP (cutsGood Wn (by decide+kernel)) (by decide+kernel)
def AB1:LN:=[8,16,128]
def AB2:LN:=[1,2,4,32,64]
def ZA:=toC16 Tw.cuts
def ZC:=toC16 (Tw.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem S4:DagCfg true S3 Q5 ZB Tw 0 0 31 3 5 32 1057 32767 AB1 AB2 ZA ZC:=mkDagCfg QF AB3 (by decide+kernel)
def UY:L LN:=[[0,1,2,3]]
def S5:=[[0x3232323232323232,A],[G4,E]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ZF:LevelN true Q5 1 S5:=levelStep_fast (nl:=0) (nx:=[]) (decHints UY 0 []) S4 (LevelN_nil true Q5 0) rfl rfl (by decide+kernel)
def ZK:=toC16 S5
theorem ZI:2=S5.length:=rfl
def S6:=[[AN,A,E],[Bf,A,E],[A,E,As],[A,E,Y]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ZG:LevelN true Q5 2 S6:=levelStep_fast (nl:=2) (nx:=ZK) (decHints UY 2 [16]) S4 ZF ZI rfl (by decide+kernel)
def ZL:=toC16 S6
theorem ZJ:4=S6.length:=rfl
def ZE:=[JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ZH:LevelN true Q5 3 ZE:=levelStep_fast (nl:=4) (nx:=ZL) (decHints UY 4 [786]) S4 ZG ZJ rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QQ:LowN true S3 Q5 4:=lowSearch QF ZH (by decide+kernel)
def Ra:Nat:=1880844493789993498
def S7:LN:=[0,1,2]
def AAh:L N3:=[(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem QA:baseOK Ra S7 AAh=true:=by decide+kernel
def AAj:L SliceD:=[]
theorem XG:∀ s ∈ AAj, SliceProp true S7 Ra s:=fun _ h => by cases h
def ADd:L (Nat×L N3):=[]
def TJ:Tabs:=(ADd.map (mkCut true AAj),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem ACr:TabsP true S7 Ra TJ:=mkTabsP (cutsGood XG (by decide+kernel)) (by decide+kernel)
def ACp:LN:=[2,8,16]
def ACq:LN:=[1,4,32,64,128]
def AAg:=toC16 TJ.cuts
def AAi:=toC16 (TJ.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem S8:DagCfg true S7 Ra AAh TJ 0 0 31 3 5 32 1057 32767 ACp ACq AAg AAi:=mkDagCfg QA ACr (by decide+kernel)
def U9:L LN:=[[0,1,2,3]]
def S9:=[[A,Hk],[0xeaeaeaeaeaeaeaea,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAl:LevelN true Ra 1 S9:=levelStep_fast (nl:=0) (nx:=[]) (decHints U9 0 []) S8 (LevelN_nil true Ra 0) rfl rfl (by decide+kernel)
def AAq:=toC16 S9
theorem AAo:2=S9.length:=rfl
def Ta:=[[AN,A,C],[X,A,C],[A,At,C],[A,HG,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAm:LevelN true Ra 2 Ta:=levelStep_fast (nl:=2) (nx:=AAq) (decHints U9 2 [16]) S8 AAl AAo rfl (by decide+kernel)
def AAr:=toC16 Ta
theorem AAp:4=Ta.length:=rfl
def AAk:=[JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAn:LevelN true Ra 3 AAk:=levelStep_fast (nl:=4) (nx:=AAr) (decHints U9 4 [531]) S8 AAm AAp rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem QD:LowN true S7 Ra 4:=lowSearch QA AAn (by decide+kernel)
def Rd:Nat:=3182967604875373612
def Tb:LN:=[0,1,2]
def AAU:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem Rf:baseOK Rd Tb AAU=true:=by decide+kernel
def AAW:L SliceD:=[]
theorem Zp:∀ s ∈ AAW, SliceProp true Tb Rd s:=fun _ h => by cases h
def ADe:L (Nat×L N3):=[]
def TT:Tabs:=(ADe.map (mkCut true AAW),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem ACQ:TabsP true Tb Rd TT:=mkTabsP (cutsGood Zp (by decide+kernel)) (by decide+kernel)
def ACO:LN:=[4,8,32]
def ACP:LN:=[1,2,16,64,128]
def AAT:=toC16 TT.cuts
def AAV:=toC16 (TT.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Tc:DagCfg true Tb Rd AAU TT 0 0 31 3 5 32 1057 32767 ACO ACP AAT AAV:=mkDagCfg Rf ACQ (by decide+kernel)
def Vw:L LN:=[[0,1,2,3]]
def Td:=[[E,0xe0e0e0e0e0e0e0e0],[0xdcdcdcdcdcdcdcdc,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAY:LevelN true Rd 1 Td:=levelStep_fast (nl:=0) (nx:=[]) (decHints Vw 0 []) Tc (LevelN_nil true Rd 0) rfl rfl (by decide+kernel)
def AA3:=toC16 Td
theorem AA1:2=Td.length:=rfl
def Te:=[[Ds,E,C],[Bf,E,C],[BC,E,C],[E,HG,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AAZ:LevelN true Rd 2 Te:=levelStep_fast (nl:=2) (nx:=AA3) (decHints Vw 2 [1]) Tc AAY AA1 rfl (by decide+kernel)
def AA4:=toC16 Te
theorem AA2:4=Te.length:=rfl
def AAX:=[JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem AA0:LevelN true Rd 3 AAX:=levelStep_fast (nl:=4) (nx:=AA4) (decHints Vw 4 [0x1203]) Tc AAZ AA2 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Sr:LowN true Tb Rd 4:=lowSearch Rf AA0 (by decide+kernel)
def Rv:Nat:=12442509728149187756
def Tf:LN:=[0,1,2]
def AA6:L N3:=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem Qv:baseOK Rv Tf AA6=true:=by decide+kernel
def AA8:L SliceD:=[]
theorem Zq:∀ s ∈ AA8, SliceProp true Tf Rv s:=fun _ h => by cases h
def ADf:L (Nat×L N3):=[]
def TU:Tabs:=(ADf.map (mkCut true AA8),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem ACT:TabsP true Tf Rv TU:=mkTabsP (cutsGood Zq (by decide+kernel)) (by decide+kernel)
def ACR:LN:=[4,8,32,128]
def ACS:LN:=[1,2,16,64]
def AA5:=toC16 TU.cuts
def AA7:=toC16 (TU.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem AA9:DagCfg true Tf Rv AA6 TU 0 0 15 4 4 16 4369 65535 ACR ACS AA5 AA7:=mkDagCfg Qv ACT (by decide+kernel)
def ADg:L LN:=[]
def ABa:=[JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABb:LevelN true Rv 2 ABa:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADg 0 []) AA9 (LevelN_nil true Rv 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Qx:LowN true Tf Rv 3:=lowSearch Qv ABb (by decide+kernel)
def Re:Nat:=9404222468949967490
def Tg:LN:=[0,1,2]
def ABd:L N3:=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem TV:baseOK Re Tg ABd=true:=by decide+kernel
def ABg:L SliceD:=[]
theorem Zr:∀ s ∈ ABg, SliceProp true Tg Re s:=fun _ h => by cases h
def ADh:L (Nat×L N3):=[]
def TW:Tabs:=(ADh.map (mkCut true ABg),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem ACW:TabsP true Tg Re TW:=mkTabsP (cutsGood Zr (by decide+kernel)) (by decide+kernel)
def ACU:LN:=[2,128]
def ACV:LN:=[1,4,8,16,32,64]
def ABc:=toC16 TW.cuts
def ABe:=toC16 (TW.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Th:DagCfg true Tg Re ABd TW 0 0 63 2 6 64 65 4095 ACU ACV ABc ABe:=mkDagCfg TV ACW (by decide+kernel)
def Vx:L LN:=[[0,1,2,3]]
def Ti:=[[Bt,BV],[Ds,BC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABi:LevelN true Re 1 Ti:=levelStep_fast (nl:=0) (nx:=[]) (decHints Vx 0 []) Th (LevelN_nil true Re 0) rfl rfl (by decide+kernel)
def ABn:=toC16 Ti
theorem ABl:2=Ti.length:=rfl
def Tj:=[[Bt,A,E],[Ds,A,C],[BV,A,C],[BC,A,E]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABj:LevelN true Re 2 Tj:=levelStep_fast (nl:=2) (nx:=ABn) (decHints Vx 4 [0x1010]) Th ABi ABl rfl (by decide+kernel)
def ABo:=toC16 Tj
theorem ABm:4=Tj.length:=rfl
def ABh:=[JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABk:LevelN true Re 3 ABh:=levelStep_fast (nl:=4) (nx:=ABo) (decHints Vx 4 [786]) Th ABj ABm rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ABf:LowN true Tg Re 4:=lowSearch TV ABk (by decide+kernel)
def Rg:Nat:=9403659510406480512
def Ss:LN:=[0,1,2,3]
def ABq:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem TX:baseOK Rg Ss ABq=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem ABv:SliceProp true Ss Rg (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) TX QF QQ (by decide+kernel)
def Vy:L SliceD:=[(12297829382473034410,4,[1,2,3],false)]
theorem Zs:∀ s ∈ Vy,SliceProp true Ss Rg s:=fun s h=>by unfold Vy at h;rcases List.mem_cons.mp h with rfl|h;exact ABv;cases h
def ADi:L (Nat×L N3):=[(0,[])]
def TY:Tabs:=(ADi.map (mkCut true Vy),[],[[]],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem ACZ:TabsP true Ss Rg TY:=mkTabsP (cutsGood Zs (by decide+kernel)) (by decide+kernel)
def ACX:LN:=[128,512,32768]
def ACY:LN:=[1,2,4,8,16,32,64,256,1024,2048,4096,8192,16384]
def ABp:=toC16 TY.cuts
def ABr:=toC16 (TY.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABs:DagCfg true Ss Rg ABq TY 1 1 8191 3 13 8192 67117057 549755813887 ACX ACY ABp ABr:=mkDagCfg TX ACZ (by decide+kernel)
def ADk:L LN:=[[0]]
def ABt:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABu:LevelN true Rg 4 ABt:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADk 2 [0x7e0]) ABs (LevelN_nil true Rg 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ADj:LowN true Ss Rg 5:=lowSearch TX ABu (by decide+kernel)
def Rw:Nat:=9845019008500271264
def Tk:LN:=[0,1,2,3]
def ABx:L N3:=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem TZ:baseOK Rw Tk ABx=true:=by decide+kernel
def ABA:L SliceD:=[]
theorem Zt:∀ s ∈ ABA, SliceProp true Tk Rw s:=fun _ h => by cases h
def ADl:L (Nat×L N3):=[]
def T0:Tabs:=(ADl.map (mkCut true ABA),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem AC2:TabsP true Tk Rw T0:=mkTabsP (cutsGood Zt (by decide+kernel)) (by decide+kernel)
def AC0:LN:=[32,128,2048,32768]
def AC1:LN:=[1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def ABw:=toC16 T0.cuts
def ABy:=toC16 (T0.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABB:DagCfg true Tk Rw ABx T0 0 0 4095 4 12 4096 68736258049 281474976710655 AC0 AC1 ABw ABy:=mkDagCfg TZ AC2 (by decide+kernel)
def ADm:L LN:=[]
def ABC:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABD:LevelN true Rw 3 ABC:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADm 0 []) ABB (LevelN_nil true Rw 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ABz:LowN true Tk Rw 4:=lowSearch TZ ABD (by decide+kernel)
def Rh:Nat:=12310777428973234904
def St:LN:=[0,1,2,3]
def ABF:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Rx:baseOK Rh St ABF=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem ABK:SliceProp true St Rh (3689348814741910323,4,[0,3,2],false):=mkSlice (w:=0) Rx QF QQ (by decide+kernel)
def Vz:L SliceD:=[(3689348814741910323,4,[0,3,2],false)]
theorem Zu:∀ s ∈ Vz,SliceProp true St Rh s:=fun s h=>by unfold Vz at h;rcases List.mem_cons.mp h with rfl|h;exact ABK;cases h
def ADn:L (Nat×L N3):=[(0,[])]
def T2:Tabs:=(ADn.map (mkCut true Vz),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem AC5:TabsP true St Rh T2:=mkTabsP (cutsGood Zu (by decide+kernel)) (by decide+kernel)
def AC3:LN:=[8,16,64,128,512,2048,8192,32768]
def AC4:LN:=[1,2,4,32,256,1024,4096,16384]
def ABE:=toC16 T2.cuts
def ABG:=toC16 (T2.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABH:DagCfg true St Rh ABF T2 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) AC3 AC4 ABE ABG:=mkDagCfg Rx AC5 (by decide+kernel)
def ADo:L LN:=[[0]]
def ABI:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABJ:LevelN true Rh 4 ABI:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADo 2 [0x5e0]) ABH (LevelN_nil true Rh 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem T1:LowN true St Rh 5:=lowSearch Rx ABJ (by decide+kernel)
def Ry:Nat:=12306273760625339080
def Tm:LN:=[0,1,2,3]
def ABM:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Tl:baseOK Ry Tm ABM=true:=by decide+kernel
def ABO:L SliceD:=[]
theorem Zv:∀ s ∈ ABO, SliceProp true Tm Ry s:=fun _ h => by cases h
def ADp:L (Nat×L N3):=[]
def T3:Tabs:=(ADp.map (mkCut true ABO),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem AC8:TabsP true Tm Ry T3:=mkTabsP (cutsGood Zv (by decide+kernel)) (by decide+kernel)
def AC6:LN:=[8,64,128,512,2048,8192,32768]
def AC7:LN:=[1,2,4,16,32,256,1024,4096,16384]
def ABL:=toC16 T3.cuts
def ABN:=toC16 (T3.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABP:DagCfg true Tm Ry ABM T3 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) AC6 AC7 ABL ABN:=mkDagCfg Tl AC8 (by decide+kernel)
def ADq:L LN:=[]
def ABQ:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABR:LevelN true Ry 3 ABQ:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADq 0 []) ABP (LevelN_nil true Ry 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VA:LowN true Tm Ry 4:=lowSearch Tl ABR (by decide+kernel)
def Ri:Nat:=9845581967043758242
def Su:LN:=[0,1,2,3]
def ABT:L N3:=[(0,0,1),(1,1,3),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Rz:baseOK Ri Su ABT=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem ABY:SliceProp true Su Ri (12297829382473034410,4,[3,2,1],true):=mkSlice (w:=1) Rz QA QD (by decide+kernel)
def VB:L SliceD:=[(12297829382473034410,4,[3,2,1],true)]
theorem Zw:∀ s ∈ VB,SliceProp true Su Ri s:=fun s h=>by unfold VB at h;rcases List.mem_cons.mp h with rfl|h;exact ABY;cases h
def ADr:L (Nat×L N3):=[(0,[])]
def T5:Tabs:=(ADr.map (mkCut true VB),[],[[]],[1,5,7,11,15],[0,2,3,4,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem ADb:TabsP true Su Ri T5:=mkTabsP (cutsGood Zw (by decide+kernel)) (by decide+kernel)
def AC9:LN:=[2,32,128,2048,32768]
def ADa:LN:=[1,4,8,16,64,256,512,1024,4096,8192,16384]
def ABS:=toC16 T5.cuts
def ABU:=toC16 (T5.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem ABV:DagCfg true Su Ri ABT T5 1 1 2047 5 11 2048 17600780175361 36028797018963967 AC9 ADa ABS ABU:=mkDagCfg Rz ADb (by decide+kernel)
def ADs:L LN:=[[0]]
def ABW:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ABX:LevelN true Ri 4 ABW:=levelStep_fast (nl:=0) (nx:=[]) (decHints ADs 2 [0x7e0]) ABV (LevelN_nil true Ri 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem T4:LowN true Su Ri 5:=lowSearch Rz ABX (by decide+kernel)
def Qy:Nat:=276975603395593176
def QN:LN:=[0,1,2,3]
def VX:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem QM:baseOK Qy QN VX=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Wy:SliceProp true QN Qy (6148914691236517205,4,[2,1,3],false):=mkSlice (w:=0) QM QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Wz:SliceProp true QN Qy (12297829382473034410,4,[1,2,3],false):=mkSlice (w:=1) QM QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WA:SliceProp true QN Qy (3689348814741910323,4,[3,0,2],false):=mkSlice (w:=0) QM QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WB:SliceProp true QN Qy (1085102592571150095,4,[0,3,1],false):=mkSlice (w:=0) QM Rf Sr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem WC:SliceProp true QN Qy (71777214294589695,3,[1,2,0],false):=mkSlice (w:=0) QM Qv Qx (by decide+kernel)
def Ty:L SliceD:=[(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[3,0,2],false),(1085102592571150095,4,[0,3,1],false),(71777214294589695,3,[1,2,0],false)]
theorem UZ:∀ s ∈ Ty,SliceProp true QN Qy s:=fun s h=>by unfold Ty at h;rcases List.mem_cons.mp h with rfl|h;exact Wy;rcases List.mem_cons.mp h with rfl|h;exact Wz;rcases List.mem_cons.mp h with rfl|h;exact WA;rcases List.mem_cons.mp h with rfl|h;exact WB;rcases List.mem_cons.mp h with rfl|h;exact WC;cases h
def AB4:L (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(0,[(1,0,1)]),(0,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,1,2)])]
def Sy:Tabs:=(AB4.map (mkCut true Ty),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem ZO:TabsP true QN Qy Sy:=mkTabsP (cutsGood UZ (by decide+kernel)) (by decide+kernel)
def ZM:LN:=[8,16,64,128,256,512]
def ZN:LN:=[1,2,4,32,1024,2048,4096,8192,16384,32768]
def Wo:=toC16 Sy.cuts
def Wp:=toC16 (Sy.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Rj:DagCfg true QN Qy VX Sy 13 13 1023 6 10 1024 1127000493261825 1152921504606846975 ZM ZN Wo Wp:=mkDagCfg QM ZO (by decide+kernel)
def Sx:L LN:=[[0,3,1,2,4,13,14,5,6,15,23,7,8,16,17,18],[19,24,25,26,27,28,9,10,11,12,20,21,22]]
def R7:=[[E,C,0xfc54fc54fc54fc54,F],[E,C,0xfca8fca8fca8fca8,F]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wr:LevelN true Qy 3 R7:=levelStep_fast (nl:=0) (nx:=[]) (decHints Sx 0 []) Rj (LevelN_nil true Qy 2) rfl rfl (by decide+kernel)
def WD:=toC16 R7
theorem Wv:2=R7.length:=rfl
def R8:=[Bp::Nb,[Bp,E,C,F,AY],[Bp,E,C,F,S],Ad::Is,Dr::Is,CP::Is,G4::Nb,0xa8a8a8a8a8a8a8a8::Nb,[A,E,FH,C,F],[A,E,C,Cf,F],[A,E,C,F,DE],[A,E,Y,F,S],[A,C,Y,F,AY],[E,C,Y,F,Ao],[E,C,F,Ao,AY],[E,C,F,Ao,S]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ws:LevelN true Qy 4 R8:=levelStep_fast (nl:=2) (nx:=WD) (decHints Sx 12 [0x261320202050]) Rj Wr Wv rfl (by decide+kernel)
def WE:=toC16 R8
theorem Ww:16=R8.length:=rfl
def R9:=[Bp::I1,Ab::Is,Ax::Is,A::Nb,[A,E,C,F,AY],Of,[E,C,F,Ao]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wt:LevelN true Qy 5 R9:=levelStep_fast (nl:=16) (nx:=WE) (decHints Sx 140 [0xb9118611b85829e0,0x1310c30010e21011,0xe210141e14eb114,0x1cb0e3411c131001,0x20fb04dbbb0e3131,0x7b4340e358b25b20,0x2069b12ba146b0e3,0x33b4a41311e37b20,0x4b3a346b20209ab3,0xb10b78b7440e1414,0x1e210bab13e2179,14]) Rj Ws Ww rfl (by decide+kernel)
def WF:=toC16 R9
theorem Wx:7=R9.length:=rfl
def Wq:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Wu:LevelN true Qy 6 Wq:=levelStep_fast (nl:=7) (nx:=WF) (decHints Sx 26 [0x32505b2020202020,0x644b4933b3432b]) Rj Wt Wx rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Tx:LowN true QN Qy 7:=lowSearch QM Wu (by decide+kernel)
def QR:Nat:=12304021926451391168
def Rk:LN:=[0,1,2,3]
def VY:L N3:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Sz:baseOK QR Rk VY=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem WL:SliceProp true Rk QR (14757395258967641292,3,[0,2,3],false):=mkSlice (w:=2) Sz Qv Qx (by decide+kernel)
def Tz:L SliceD:=[(14757395258967641292,3,[0,2,3],false)]
theorem U0:∀ s ∈ Tz,SliceProp true Rk QR s:=fun s h=>by unfold Tz at h;rcases List.mem_cons.mp h with rfl|h;exact WL;cases h
def AB5:L (Nat×L N3):=[(0,[])]
def SA:Tabs:=(AB5.map (mkCut true Tz),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem ZR:TabsP true Rk QR SA:=mkTabsP (cutsGood U0 (by decide+kernel)) (by decide+kernel)
def ZP:LN:=[64,128,512,2048,8192,32768]
def ZQ:LN:=[1,2,4,8,16,32,256,1024,4096,16384]
def WG:=toC16 SA.cuts
def WH:=toC16 (SA.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem WI:DagCfg true Rk QR VY SA 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZP ZQ WG WH:=mkDagCfg Sz ZR (by decide+kernel)
def AB7:L LN:=[[0]]
def WJ:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WK:LevelN true QR 3 WJ:=levelStep_fast (nl:=0) (nx:=[]) (decHints AB7 1 [0]) WI (LevelN_nil true QR 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem AB6:LowN true Rk QR 4:=lowSearch Sz WK (by decide+kernel)
def QS:Nat:=11004713608083445944
def Rl:LN:=[0,1,2,3]
def VZ:L N3:=[(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem SB:baseOK QS Rl VZ=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem WR:SliceProp true Rl QS (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) SB Rf Sr (by decide+kernel)
def TA:L SliceD:=[(17361641481138401520,4,[3,1,0],true)]
theorem U1:∀ s ∈ TA,SliceProp true Rl QS s:=fun s h=>by unfold TA at h;rcases List.mem_cons.mp h with rfl|h;exact WR;cases h
def AB8:L (Nat×L N3):=[(0,[])]
def SC:Tabs:=(AB8.map (mkCut true TA),[],[[]],[3,4,5,7,11,12,15],[0,1,2,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem ZU:TabsP true Rl QS SC:=mkTabsP (cutsGood U1 (by decide+kernel)) (by decide+kernel)
def ZS:LN:=[8,16,32,128,2048,4096,32768]
def ZT:LN:=[1,2,4,64,256,512,1024,8192,16384]
def WM:=toC16 SC.cuts
def WN:=toC16 (SC.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem WO:DagCfg true Rl QS VZ SC 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) ZS ZT WM WN:=mkDagCfg SB ZU (by decide+kernel)
def ACa:L LN:=[[0]]
def WP:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WQ:LevelN true QS 4 WP:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACa 2 [0x5e0]) WO (LevelN_nil true QS 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem AB9:LowN true Rl QS 5:=lowSearch SB WQ (by decide+kernel)
def Q6:Nat:=16918030148870662856
def RK:LN:=[0,1,2,3]
def V0:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem Rm:baseOK Q6 RK V0=true:=by decide+kernel
def V1:L SliceD:=[]
theorem U2:∀ s ∈ V1, SliceProp true RK Q6 s:=fun _ h => by cases h
def ACb:L (Nat×L N3):=[]
def SE:Tabs:=(ACb.map (mkCut true V1),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem ZX:TabsP true RK Q6 SE:=mkTabsP (cutsGood U2 (by decide+kernel)) (by decide+kernel)
def ZV:LN:=[8,64,128,512,2048,8192,16384,32768]
def ZW:LN:=[1,2,4,16,32,256,1024,4096]
def WS:=toC16 SE.cuts
def WT:=toC16 (SE.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem WU:DagCfg true RK Q6 V0 SE 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) ZV ZW WS WT:=mkDagCfg Rm ZX (by decide+kernel)
def ACc:L LN:=[]
def WV:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem WW:LevelN true Q6 3 WV:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACc 0 []) WU (LevelN_nil true Q6 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SD:LowN true RK Q6 4:=lowSearch Rm WW (by decide+kernel)
def QB:Nat:=11002461773909498032
def QU:LN:=[0,1,2,3]
def V2:L N3:=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem QT:baseOK QB QU V2=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem W5:SliceProp true QU QB (17361641481138401520,4,[3,1,0],true):=mkSlice (w:=4) QT Rf Sr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem W6:SliceProp true QU QB (18374966859414961920,4,[0,1,2],false):=mkSlice (w:=8) QT QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem W7:SliceProp true QU QB (12297829382473034410,3,[1,2,3],false):=mkSlice (w:=1) QT Qv Qx (by decide+kernel)
def TD:L SliceD:=[(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false)]
theorem U3:∀ s ∈ TD,SliceProp true QU QB s:=fun s h=>by unfold TD at h;rcases List.mem_cons.mp h with rfl|h;exact W5;rcases List.mem_cons.mp h with rfl|h;exact W6;rcases List.mem_cons.mp h with rfl|h;exact W7;cases h
def ACd:L (Nat×L N3):=[(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def SF:Tabs:=(ACd.map (mkCut true TD),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem Z0:TabsP true QU QB SF:=mkTabsP (cutsGood U3 (by decide+kernel)) (by decide+kernel)
def ZY:LN:=[16,32,128,2048,4096,32768]
def ZZ:LN:=[1,2,4,8,64,256,512,1024,8192,16384]
def WX:=toC16 SF.cuts
def WY:=toC16 (SF.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Sa:DagCfg true QU QB V2 SF 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 ZY ZZ WX WY:=mkDagCfg QT Z0 (by decide+kernel)
def TC:L LN:=[[0,1,2,5,3,4,6]]
def Sb:=[[0x50f050f050f050f0,BX,A,E],[BV,BX,E,C]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem W0:LevelN true QB 3 Sb:=levelStep_fast (nl:=0) (nx:=[]) (decHints TC 0 []) Sa (LevelN_nil true QB 2) rfl rfl (by decide+kernel)
def W8:=toC16 Sb
theorem W3:2=Sb.length:=rfl
def Sc:=[Ds::Is,BV::Is,BX::JY]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem W1:LevelN true QB 4 Sc:=levelStep_fast (nl:=2) (nx:=W8) (decHints TC 9 [0x242354113]) Sa W0 W3 rfl (by decide+kernel)
def W9:=toC16 Sc
theorem W4:3=Sc.length:=rfl
def WZ:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem W2:LevelN true QB 5 WZ:=levelStep_fast (nl:=3) (nx:=W9) (decHints TC 16 [0x11e01e1611e02523,0x1e01e]) Sa W1 W4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TB:LowN true QU QB 6:=lowSearch QT W2 (by decide+kernel)
def QO:Nat:=200976200024851146
def Q8:LN:=[0,1,2,3]
def V3:L N3:=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem Q7:baseOK QO Q8 V3=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xg:SliceProp true Q8 QO (12297829382473034410,3,[3,2,1],true):=mkSlice (w:=1) Q7 Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Xh:SliceProp true Q8 QO (71777214294589695,3,[1,0,2],false):=mkSlice (w:=0) Q7 Qv Qx (by decide+kernel)
def TF:L SliceD:=[(12297829382473034410,3,[3,2,1],true),(71777214294589695,3,[1,0,2],false)]
theorem U4:∀ s ∈ TF,SliceProp true Q8 QO s:=fun s h=>by unfold TF at h;rcases List.mem_cons.mp h with rfl|h;exact Xg;rcases List.mem_cons.mp h with rfl|h;exact Xh;cases h
def ACe:L (Nat×L N3):=[(0,[]),(1,[])]
def SG:Tabs:=(ACe.map (mkCut true TF),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem Z3:TabsP true Q8 QO SG:=mkTabsP (cutsGood U4 (by decide+kernel)) (by decide+kernel)
def Z1:LN:=[2,8,64,128,512]
def Z2:LN:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def Xa:=toC16 SG.cuts
def Xb:=toC16 (SG.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Ts:DagCfg true Q8 QO V3 SG 2 2 2047 5 11 2048 17600780175361 36028797018963967 Z1 Z2 Xa Xb:=mkDagCfg Q7 Z3 (by decide+kernel)
def V4:L LN:=[[0,1,2,3]]
def Sd:=[P::JY,Bt::I1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xd:LevelN true QO 3 Sd:=levelStep_fast (nl:=0) (nx:=[]) (decHints V4 0 []) Ts (LevelN_nil true QO 2) rfl rfl (by decide+kernel)
def Xi:=toC16 Sd
theorem Xf:2=Sd.length:=rfl
def Xc:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xe:LevelN true QO 4 Xc:=levelStep_fast (nl:=2) (nx:=Xi) (decHints V4 4 [0x2130]) Ts Xd Xf rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem TE:LowN true Q8 QO 5:=lowSearch Q7 Xe (by decide+kernel)
def Q9:Nat:=12154274953883855020
def RL:LN:=[0,1,2,3]
def V5:L N3:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem SH:baseOK Q9 RL V5=true:=by decide+kernel
def V7:L SliceD:=[]
theorem U5:∀ s ∈ V7, SliceProp true RL Q9 s:=fun _ h => by cases h
def ACf:L (Nat×L N3):=[]
def SI:Tabs:=(ACf.map (mkCut true V7),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem Z6:TabsP true RL Q9 SI:=mkTabsP (cutsGood U5 (by decide+kernel)) (by decide+kernel)
def Z4:LN:=[4,8,32,128,2048,8192,32768]
def Z5:LN:=[1,2,16,64,256,512,1024,4096,16384]
def Xj:=toC16 SI.cuts
def Xk:=toC16 (SI.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Xl:DagCfg true RL Q9 V5 SI 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) Z4 Z5 Xj Xk:=mkDagCfg SH Z6 (by decide+kernel)
def ACg:L LN:=[]
def Xm:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xn:LevelN true Q9 3 Xm:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACg 0 []) Xl (LevelN_nil true Q9 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem V6:LowN true RL Q9 4:=lowSearch SH Xn (by decide+kernel)
def QV:Nat:=12311903346060208860
def Rn:LN:=[0,1,2,3]
def V8:L N3:=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem SJ:baseOK QV Rn V8=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xt:SliceProp true Rn QV (3689348814741910323,4,[0,3,2],false):=mkSlice (w:=0) SJ QF QQ (by decide+kernel)
def TG:L SliceD:=[(3689348814741910323,4,[0,3,2],false)]
theorem U6:∀ s ∈ TG,SliceProp true Rn QV s:=fun s h=>by unfold TG at h;rcases List.mem_cons.mp h with rfl|h;exact Xt;cases h
def ACh:L (Nat×L N3):=[(0,[])]
def SK:Tabs:=(ACh.map (mkCut true TG),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem Z9:TabsP true Rn QV SK:=mkTabsP (cutsGood U6 (by decide+kernel)) (by decide+kernel)
def Z7:LN:=[4,8,16,64,128,512,2048,8192,32768]
def Z8:LN:=[1,2,32,256,1024,4096,16384]
def Xo:=toC16 SK.cuts
def Xp:=toC16 (SK.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Xq:DagCfg true Rn QV V8 SK 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) Z7 Z8 Xo Xp:=mkDagCfg SJ Z9 (by decide+kernel)
def ACj:L LN:=[[0]]
def Xr:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xs:LevelN true QV 4 Xr:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACj 2 [0x5e0]) Xq (LevelN_nil true QV 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACi:LowN true Rn QV 5:=lowSearch SJ Xs (by decide+kernel)
def QW:Nat:=10991202603039758472
def Ro:LN:=[0,1,2,3]
def V9:L N3:=[(0,2,3),(1,1,3),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem SL:baseOK QW Ro V9=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Xz:SliceProp true Ro QW (17361641481138401520,4,[0,1,3],false):=mkSlice (w:=4) SL QF QQ (by decide+kernel)
def TH:L SliceD:=[(17361641481138401520,4,[0,1,3],false)]
theorem U7:∀ s ∈ TH,SliceProp true Ro QW s:=fun s h=>by unfold TH at h;rcases List.mem_cons.mp h with rfl|h;exact Xz;cases h
def ACk:L (Nat×L N3):=[(0,[])]
def SM:Tabs:=(ACk.map (mkCut true TH),[],[[]],[3,7,11,12,15],[0,1,2,4,5,6,8,9,10,13,14])
set_option maxHeartbeats 0 in
theorem AAc:TabsP true Ro QW SM:=mkTabsP (cutsGood U7 (by decide+kernel)) (by decide+kernel)
def AAa:LN:=[8,128,2048,4096,32768]
def AAb:LN:=[1,2,4,16,32,64,256,512,1024,8192,16384]
def Xu:=toC16 SM.cuts
def Xv:=toC16 (SM.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Xw:DagCfg true Ro QW V9 SM 1 1 2047 5 11 2048 17600780175361 36028797018963967 AAa AAb Xu Xv:=mkDagCfg SL AAc (by decide+kernel)
def ACm:L LN:=[[0]]
def Xx:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Xy:LevelN true QW 4 Xx:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACm 2 [0xae0]) Xw (LevelN_nil true QW 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACl:LowN true Ro QW 5:=lowSearch SL Xy (by decide+kernel)
def QX:Nat:=12305147843538365124
def Rp:LN:=[0,1,2,3]
def Wa:L N3:=[(0,2,3),(1,0,2),(2,3,7),(3,1,9)]
set_option maxHeartbeats 0 in
theorem RM:baseOK QX Rp Wa=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem XF:SliceProp true Rp QX (14757395258967641292,4,[3,2,0],true):=mkSlice (w:=2) RM QA QD (by decide+kernel)
def TI:L SliceD:=[(14757395258967641292,4,[3,2,0],true)]
theorem U8:∀ s ∈ TI,SliceProp true Rp QX s:=fun s h=>by unfold TI at h;rcases List.mem_cons.mp h with rfl|h;exact XF;cases h
def ACn:L (Nat×L N3):=[(0,[])]
def SN:Tabs:=(ACn.map (mkCut true TI),[],[[]],[2,6,7,9,11,13,15],[0,1,3,4,5,8,10,12,14])
set_option maxHeartbeats 0 in
theorem AAf:TabsP true Rp QX SN:=mkTabsP (cutsGood U8 (by decide+kernel)) (by decide+kernel)
def AAd:LN:=[4,64,128,512,2048,8192,32768]
def AAe:LN:=[1,2,8,16,32,256,1024,4096,16384]
def XA:=toC16 SN.cuts
def XB:=toC16 (SN.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem XC:DagCfg true Rp QX Wa SN 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) AAd AAe XA XB:=mkDagCfg RM AAf (by decide+kernel)
def ACo:L LN:=[[0]]
def XD:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XE:LevelN true QX 4 XD:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACo 2 [0x5e0]) XC (LevelN_nil true QX 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Wb:LowN true Rp QX 5:=lowSearch RM XE (by decide+kernel)
def QY:Nat:=12162156373492672712
def Rq:LN:=[0,1,2,3]
def Wc:L N3:=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem Rb:baseOK QY Rq Wc=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem XM:SliceProp true Rq QY (17361641481138401520,3,[0,1,3],false):=mkSlice (w:=4) Rb Qv Qx (by decide+kernel)
def TK:L SliceD:=[(17361641481138401520,3,[0,1,3],false)]
theorem Va:∀ s ∈ TK,SliceProp true Rq QY s:=fun s h=>by unfold TK at h;rcases List.mem_cons.mp h with rfl|h;exact XM;cases h
def ACs:L (Nat×L N3):=[(0,[])]
def SP:Tabs:=(ACs.map (mkCut true TK),[],[[]],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem AAu:TabsP true Rq QY SP:=mkTabsP (cutsGood Va (by decide+kernel)) (by decide+kernel)
def AAs:LN:=[8,64,128,2048,8192,32768]
def AAt:LN:=[1,2,4,16,32,256,512,1024,4096,16384]
def XH:=toC16 SP.cuts
def XI:=toC16 (SP.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem XJ:DagCfg true Rq QY Wc SP 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 AAs AAt XH XI:=mkDagCfg Rb AAu (by decide+kernel)
def ACt:L LN:=[[0]]
def XK:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XL:LevelN true QY 4 XK:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACt 2 [0]) XJ (LevelN_nil true QY 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem SO:LowN true Rq QY 5:=lowSearch Rb XL (by decide+kernel)
def Rc:Nat:=182961526633267850
def RN:LN:=[0,1,2,3]
def Wd:L N3:=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem SQ:baseOK Rc RN Wd=true:=by decide+kernel
def Wf:L SliceD:=[]
theorem Vb:∀ s ∈ Wf, SliceProp true RN Rc s:=fun _ h => by cases h
def ACu:L (Nat×L N3):=[]
def SR:Tabs:=(ACu.map (mkCut true Wf),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem AAx:TabsP true RN Rc SR:=mkTabsP (cutsGood Vb (by decide+kernel)) (by decide+kernel)
def AAv:LN:=[2,8,128,512]
def AAw:LN:=[1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def XN:=toC16 SR.cuts
def XO:=toC16 (SR.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem XP:DagCfg true RN Rc Wd SR 0 0 4095 4 12 4096 68736258049 281474976710655 AAv AAw XN XO:=mkDagCfg SQ AAx (by decide+kernel)
def ACv:L LN:=[]
def XQ:=[Is]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XR:LevelN true Rc 3 XQ:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACv 0 []) XP (LevelN_nil true Rc 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem We:LowN true RN Rc 4:=lowSearch SQ XR (by decide+kernel)
def QZ:Nat:=12153153434843393192
def Rr:LN:=[0,1,2,3,4]
def Wg:L N3:=[(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem SS:baseOK QZ Rr Wg=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem XX:SliceProp true Rr QZ (18374966859414961920,4,[0,1,2,4],false):=mkSlice (w:=8) SS SH V6 (by decide+kernel)
def TL:L SliceD:=[(18374966859414961920,4,[0,1,2,4],false)]
theorem Vc:∀ s ∈ TL,SliceProp true Rr QZ s:=fun s h=>by unfold TL at h;rcases List.mem_cons.mp h with rfl|h;exact XX;cases h
def ACw:L (Nat×L N3):=[(0,[])]
def ST:Tabs:=(ACw.map (mkCut true TL),[],[[]],[3,5,7,10,11,13,15,19,21,23,27,29,31],[0,1,2,4,6,8,9,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem AAA:TabsP true Rr QZ ST:=mkTabsP (cutsGood Vc (by decide+kernel)) (by decide+kernel)
def AAy:LN:=[8,32,128,1024,2048,8192,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def AAz:LN:=[1,2,4,16,64,256,512,4096,16384,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def XS:=toC16 ST.cuts
def XT:=toC16 (ST.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem XU:DagCfg true Rr QZ Wg ST 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) AAy AAz XS XT:=mkDagCfg SS AAA (by decide+kernel)
def ACy:L LN:=[[0]]
def XV:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem XW:LevelN true QZ 4 XV:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACy 1 [0]) XU (LevelN_nil true QZ 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACx:LowN true Rr QZ 5:=lowSearch SS XW (by decide+kernel)
def Q0:Nat:=10991228956959092864
def Rs:LN:=[0,1,2,3,4]
def Wh:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,4,12),(4,3,19)]
set_option maxHeartbeats 0 in
theorem SU:baseOK Q0 Rs Wh=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem X3:SliceProp true Rs Q0 (18374966859414961920,6,[0,1,2,4],false):=mkSlice (w:=8) SU QT TB (by decide+kernel)
def TM:L SliceD:=[(18374966859414961920,6,[0,1,2,4],false)]
theorem Vd:∀ s ∈ TM,SliceProp true Rs Q0 s:=fun s h=>by unfold TM at h;rcases List.mem_cons.mp h with rfl|h;exact X3;cases h
def ACz:L (Nat×L N3):=[(0,[])]
def SV:Tabs:=(ACz.map (mkCut true TM),[],[[]],[7,12,13,15,19,23,27,28,31],[0,1,2,3,4,5,6,8,9,10,11,14,16,17,18,20,21,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem AAD:TabsP true Rs Q0 SV:=mkTabsP (cutsGood Vd (by decide+kernel)) (by decide+kernel)
def AAB:LN:=[128,4096,8192,32768,524288,8388608,134217728,268435456,2147483648]
def AAC:LN:=[1,2,4,8,16,32,64,256,512,1024,2048,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,536870912,1073741824]
def XY:=toC16 SV.cuts
def XZ:=toC16 (SV.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem X0:DagCfg true Rs Q0 Wh SV 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) AAB AAC XY XZ:=mkDagCfg SU AAD (by decide+kernel)
def ACB:L LN:=[[0]]
def X1:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem X2:LevelN true Q0 6 X1:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACB 2 [0x1cfe0]) X0 (LevelN_nil true Q0 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACA:LowN true Rs Q0 7:=lowSearch SU X2 (by decide+kernel)
def Qq:Nat:=12154309691579353156
def Qs:LN:=[0,1,2,3,4]
def Wi:L N3:=[(0,2,3),(1,0,2),(2,10,14),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem Qt:baseOK Qq Qs Wi=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Yg:SliceProp true Qs Qq (14757395258967641292,7,[2,4,3,0],true):=mkSlice (w:=2) Qt QM Tx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yh:SliceProp true Qs Qq (71777214294589695,6,[4,0,1,2],false):=mkSlice (w:=0) Qt QT TB (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yi:SliceProp true Qs Qq (1085102592571150095,5,[1,0,4,3],false):=mkSlice (w:=0) Qt Rz T4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yj:SliceProp true Qs Qq (17361641481138401520,5,[0,1,3,4],false):=mkSlice (w:=4) Qt RM Wb (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yk:SliceProp true Qs Qq (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) Qt Rb SO (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yl:SliceProp true Qs Qq (281470681808895,5,[1,3,2,0],false):=mkSlice (w:=0) Qt Rz T4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ym:SliceProp true Qs Qq (6148914691236517205,4,[1,2,3,4],false):=mkSlice (w:=0) Qt SQ We (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yn:SliceProp true Qs Qq (12297829382473034410,4,[1,4,2,3],false):=mkSlice (w:=1) Qt Rm SD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yo:SliceProp true Qs Qq (18446462603027742720,4,[0,1,2,3],false):=mkSlice (w:=16) Qt SH V6 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Yp:SliceProp true Qs Qq (868082074056920076,4,[3,4,0],true):=mkSlice (w:=2) Qt QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vf:SliceProp true Qs Qq (13889313184910721216,4,[4,3,0],true):=mkSlice (w:=6) Qt QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vg:SliceProp true Qs Qq (57421771435671756,4,[2,0,4],true):=mkSlice (w:=2) Qt Rf Sr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vh:SliceProp true Qs Qq (67555025218437360,4,[0,4,1],false):=mkSlice (w:=4) Qt QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vi:SliceProp true Qs Qq (225176545447116,4,[0,2,3],true):=mkSlice (w:=2) Qt QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vj:SliceProp true Qs Qq (16557098929935,4,[1,0,3],false):=mkSlice (w:=0) Qt TV ABf (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vk:SliceProp true Qs Qq (4919131752989213764,3,[4,3,2],true):=mkSlice (w:=2) Qt Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vl:SliceProp true Qs Qq (17294086455919964160,3,[0,1,4],false):=mkSlice (w:=12) Qt Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vm:SliceProp true Qs Qq (71776119077928960,3,[0,1,2],false):=mkSlice (w:=16) Qt Qv Qx (by decide+kernel)
def TN:L SliceD:=[(14757395258967641292,7,[2,4,3,0],true),(71777214294589695,6,[4,0,1,2],false),(1085102592571150095,5,[1,0,4,3],false),(17361641481138401520,5,[0,1,3,4],false),(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[1,3,2,0],false),(6148914691236517205,4,[1,2,3,4],false),(12297829382473034410,4,[1,4,2,3],false),(18446462603027742720,4,[0,1,2,3],false),(868082074056920076,4,[3,4,0],true),(13889313184910721216,4,[4,3,0],true),(57421771435671756,4,[2,0,4],true),(67555025218437360,4,[0,4,1],false),(225176545447116,4,[0,2,3],true),(16557098929935,4,[1,0,3],false),(4919131752989213764,3,[4,3,2],true),(17294086455919964160,3,[0,1,4],false),(71776119077928960,3,[0,1,2],false)]
set_option maxHeartbeats 0 in
theorem Ve:∀ s ∈ TN,SliceProp true Qs Qq s:=fun s h=>by unfold TN at h;rcases List.mem_cons.mp h with rfl|h;exact Yg;rcases List.mem_cons.mp h with rfl|h;exact Yh;rcases List.mem_cons.mp h with rfl|h;exact Yi;rcases List.mem_cons.mp h with rfl|h;exact Yj;rcases List.mem_cons.mp h with rfl|h;exact Yk;rcases List.mem_cons.mp h with rfl|h;exact Yl;rcases List.mem_cons.mp h with rfl|h;exact Ym;rcases List.mem_cons.mp h with rfl|h;exact Yn;rcases List.mem_cons.mp h with rfl|h;exact Yo;rcases List.mem_cons.mp h with rfl|h;exact Yp;rcases List.mem_cons.mp h with rfl|h;exact Vf;rcases List.mem_cons.mp h with rfl|h;exact Vg;rcases List.mem_cons.mp h with rfl|h;exact Vh;rcases List.mem_cons.mp h with rfl|h;exact Vi;rcases List.mem_cons.mp h with rfl|h;exact Vj;rcases List.mem_cons.mp h with rfl|h;exact Vk;rcases List.mem_cons.mp h with rfl|h;exact Vl;rcases List.mem_cons.mp h with rfl|h;exact Vm;cases h
def ACC:L (Nat×L N3):=[(2,[]),(3,[]),(5,[]),(4,[]),(1,[]),(9,[]),(6,[]),(8,[]),(10,[]),(7,[]),(14,[]),(0,[]),(12,[]),(13,[]),(17,[]),(11,[]),(15,[]),(16,[]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(1,1,2)]),(1,[(0,0,1)]),(1,[(0,0,3)]),(1,[(2,0,1)]),(9,[(3,1,2)]),(12,[(3,1,2)]),(0,[(1,2,1),(3,3,4)]),(0,[(1,3,2),(2,4,1)]),(9,[(1,0,1)]),(0,[(2,3,2),(1,4,1)]),(1,[(0,0,3),(0,0,1)])]
def SW:Tabs:=(ACC.map (mkCut true TN),[],[[]],[2,6,11,14,15,18,19,21,23,27,29,31],[0,1,3,4,5,7,8,9,10,12,13,16,17,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem AAG:TabsP true Qs Qq SW:=mkTabsP (cutsGood Ve (by decide+kernel)) (by decide+kernel)
def AAE:LN:=[4,64,2048,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def AAF:LN:=[1,2,8,16,32,128,256,512,1024,4096,8192,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def X4:=toC16 SW.cuts
def X5:=toC16 (SW.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Q4:DagCfg true Qs Qq Wi SW 33 33 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) AAE AAF X4 X5:=mkDagCfg Qt AAG (by decide+kernel)
def RO:L LN:=[[0,2,1,3,5,10,7,8,6,4,13,12,9,14,11,16],[15,17,18,19,33,34,41,35,39,20,36,38,40,44,50,21],[42,43,45,46,47,48,49,51,22,23,24,25,26,37,52,53],[54,55,27,28,29,62,63,67,68,74,75,76,81,30,31,32],[56,57,58,59,60,61,64,65,66,69,70,71,72,73,77,78],[79,80,82,83,84,85,86,87]]
def Se:=[[Az,Cn,A,B5,F],A2::Cn::Nq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem X7:LevelN true Qq 4 Se:=levelStep_fast (nl:=0) (nx:=[]) (decHints RO 0 []) Q4 (LevelN_nil true Qq 3) rfl rfl (by decide+kernel)
def Yq:=toC16 Se
theorem Yc:2=Se.length:=rfl
def Sf:=[Az::Cn::Nq,Az::CG::It,[Az,A,E,AX,B5,F],[Az,A,E,AX,As,F],[Az,A,E,0xf0f0aaaaf0f0aaaa,C,F],Am::BD::Is,[A7,A,E,AX,F],A2::LH,Bp::OU,Bp::OV,0xaaf0fa00aaf0fa::Io,Cn::A::NN,0xf0affaa0f0affaa::Io,0x5555aaaa5555aaaa::Is,0x5a5a5a5a5a5a5a5a::IS,He::OW,Fz::E::NN,BD::LH,[A,E,EJ,F,Ao,D],[A,E,C,0xf0fa00aaf0fa00aa,F,D],[A,E,C,F,0xffaa0f0affaa0f0a,D],[A,E,C,F,0xfff05550fff05550,D],[A,E,C,F,0xfff0aaa0fff0aaa0,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem X8:LevelN true Qq 5 Sf:=levelStep_fast (nl:=2) (nx:=Yq) (decHints RO 41 [0x761559b32aa59b11,0xb17023ab55775722,0x2040f144aa6b0a]) Q4 X7 Yc rfl (by decide+kernel)
def Yr:=toC16 Sf
theorem Yd:23=Sf.length:=rfl
def Sg:=[Az::Am::Is,Az::AM::Is,Az::LH,Az::MF,Az::A::E::NO,Az::JR,Az::JK,Az::Iz,Az::KO,Az::MN,Am::Bp::Io,Am::JK,Am::IH,A7::Is,A7::Io,A2::Io,Ck::Io,Bp::Bf::Io,Bp::OX,Bp::J1,Bp::J5,Bt::Bf::IS,Bt::J5,0xa0aaaaa0a0aaaaa::Io,OU,Fe::J5,Ay::IS,CG::Io,0x5555550055555500::Io,BC::JK,BC::A::E::KW,Fx::Io,Hc::Io,He::Io,BL::JK,BL::KO,Fz::Io,BD::Io,A::OV,A::FB::It,A::Ex::It,A::E::AX::NN,A::E::AX::Ke,A::E::AX::KW,MF,Nc,[A,E,C,Dz,F],OY,Og,OZ,O0,[A,E,C,0xff50ff50ff50ff50,D],[A,E,C,CB,D],Lv,MN]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem X9:LevelN true Qq 6 Sg:=levelStep_fast (nl:=23) (nx:=Yr) (decHints RO 1077 [0x2b62261d61160e26,0x81d2b111d0e61b66,0x1aa51a18188118c1,0x6b6b50e2cb12daa1,0xea59b1a115fb11b,0x584b440e82b51161,0xb2b60e8682b82b82,0x616cb052860e5654,0x2ec39cc0b61fb502,0x81161ab85d228390,0x86564b4b2b110118,0x80b82b80584b870e,0x6cb64b4b2b60e86,0xbc1b619385c306c,0x29966911616b4d03,0xf6b0b60c0b6b292,0x6561b61162265562,0xe70b60b6db2e2767,0x71e21b0b1b0b1e21,0xe20744610011e23e,0xe71b665229339061,0x156651e2db627660,0x133102209d446199,0x3361c69d32b1b633,0x102207446861b8,0x30b3322673765221,0xb102033d01b2b1b9,0x9c020dfc93bb5b6,0x54400402052240,0x211293392e0801e4,0xe02e410e40110080,0xbb2c7d1e01e13e41,0x201e15e019b1e17d,0x56651e31e700fe26,0x47221e376671e373,0x6131b0e033022074,0x7ab1b1e31b227716,0x2208d441b330b33,0x66331b8d19913113,0x4509c2004200b30d,0x2074481e24424004,0xe27801109339081e,0x811227727110b880,0x3581e11e30220a44,0x220744822513a113,0xc332278186130030,0xc1b0e1812b93378a,0x1b51b0ea111b88,0x44122193391e01e4,0xb448331e4868bc00,0x1991380e13302204,0xcec334b8680e34b8,0x61b5c1b0044000c3,0x11b93391e01e461b,0x31b51150441221b2,0x11e302201b44a113,0x1b0b227722113a1e,0x1093390220744711,0x7c030932c5b7701,0xb3c0b6b50b1c16b2,0xe1610ea0b0b5116,0xb225fc0b0e50b199,0x704fb500801120,0x1e20b20e0201e424,0x8cc81e01e450bdb6,0x57e09e41e058682b,0x56651e31e01e4566,0xe37e01e41e3431e0,0xb1b0b1e11e21e71,0xe15e23e71e11e21b,0x91e03e411b111e03,0x91bac211b1221933,0xb1919882b32626d3,0x320202b346430f32,0xe71010880e31313,0x9395620202246476,0x51b51e31e01e4223,0x5e01e41e3431e01b,0xe11e35858a8a81e3,0x11e31e11e3a31e51,0x11e31e01e42e151e,0x2e01e11e3431e01e,0xb81e278781e11e03,0x664e71e258680b80,0x56657e27]) Q4 X8 Yd rfl (by decide+kernel)
def Ys:=toC16 Sg
theorem Ye:55=Sg.length:=rfl
def Sh:=[Az::Io,O1,Bp::Io,MO,Ag::Io,Bt::Io,Ak::Io,Bf::Io,OX,BC::Io,BL::Io,J1,JR,JK,Iz,J5,Kh,Lw]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ya:LevelN true Qq 7 Sh:=levelStep_fast (nl:=55) (nx:=Ys) (decHints RO 1074 [0x88b4b484a8b80e1,0x1f0fb528c1f25c2d,0x7bbb692b3832b983,0x2b8db8580c84b8a8,0x2b58ba51ab1bb611,0x18b668b1a8b8ba8b,0x6119b66cb12b51c5,0xe0e0f0e001f0e016,0x90e033e040e040,0x10b6c2c0b1e01e42,0x1e413e41e019b665,0x39335167c6117e01,0x32323034c0e340e,0x85b810e371f311e3,0x4d8392e33c80b84b,0x1e3935b0b0b4ccc8,0xb3d92e35b4c5b4c,0xb0e00b0e01e30b6c,0xe022e040e040e00,0xe51e31e01e410e05,0x33e01e41e3931e01,0xf0e111f0e11e31e0,0x212101a0e140e1c0,0xe31e51ea0e131101,0x31e11e3931e51e11,0xe20e0133e151e11e,0xe290e233e270e240,0x2200744810e281f0,0x586d80b80b805d0,0x474747747700e27,0xe250b0b52020202,0xe240e2b0f0e221f,0x74470e090e233e27,0x2701e11e0b500e20,0x2501e147747700e,0xe02002e100220022,0x1e091f34e040e040,0x2e03e410e050e099,0xb51b51b3c1b0b05d,0x2e56e07e40e04001,0x2101a0e140e17b11,0xa0e190e130e10121,0xb0d1b51b5a1ba1ba,0xea1e51ab2e11bcc1,0xe02005e11e51e13,0xe090e033e040e04,0xd82e0bd03e410e05,0x7e4041e058580b8a,0xe140e18b111e55e0,0x1f31e101212101a0,0x8aa8aa80e1991e1a,0x52e1dd1ec8cd8585,0x1e11e51a1e13ea1e,0xf061f0e01e42e15,0x3ded0b0e000f1e05,0x3b040e01cb1e10b,0x1e13e4043e060f04,0x991e0b1f34e014,0xfd111e0100fc2e02,0x2e0220bd074470e1,0x1b0c1b51b0b1b0b,0x7747742e272700e2,0xf020200e247474,0x1f11e230e290e202,0x50b0b5228c9c1e25,0x1b0b1bad1b5b1beb,0xb1bdb1bcd393e393,0xe3eb2e3935b0b0be,0x2302e35beb5beb42,0x94e30b2c0bed2303,0x20744713ac0e3133,0xf2e2d0f21e39302,0xe393022051c10f59,0x300474742e2721,0x2391e30e020202e2,0x51ba1b7b22bc0e21,0xd11b4d1b2b1b6d1b,0xb2b57ba52e1bb61d,0x67b7b1661a7b7ba7,0x6612b510f54a7b64,0xb1661270f0626051,0x47bb8b632b963692,0x5216611e0b022074,0x41477477022052e2,0x100202042e27216,0xe032e29216612e20,0x2e350b0b5dcaadc0,0x5a0f2e3f0f316619,0xc316611e39350b0b,0x7c66fd192e342e3d,0xf323032341f3031,0x3932e1331318]) Q4 X9 Ye rfl (by decide+kernel)
def Yt:=toC16 Sh
theorem Yf:18=Sh.length:=rfl
def X6:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yb:LevelN true Qq 8 X6:=levelStep_fast (nl:=18) (nx:=Yt) (decHints RO 34 [0xb8c91c0c7c5c1e3b,0xb91e3bbb9bac6c9c,0x2c9fb9c91e3b91e3,0x2d93c9dbabbc]) Q4 Ya Yf rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACD:LowN true Qs Qq 9:=lowSearch Qt Yb (by decide+kernel)
def Qz:Nat:=12153183499614472192
def QE:LN:=[0,1,2,3,4]
def Wj:L N3:=[(0,10,11),(1,9,11),(2,10,14),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem QP:baseOK Qz QE Wj=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem YC:SliceProp true QE Qz (18374966859414961920,5,[0,1,2,4],false):=mkSlice (w:=8) QP Rb SO (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YD:SliceProp true QE Qz (12297829382473034410,4,[1,4,2,3],false):=mkSlice (w:=1) QP Rm SD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YE:SliceProp true QE Qz (14757395258967641292,4,[0,3,2,4],false):=mkSlice (w:=2) QP Tl VA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YF:SliceProp true QE Qz (17361641481138401520,4,[0,1,3,4],false):=mkSlice (w:=4) QP Sz AB6 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YG:SliceProp true QE Qz (13889313184910721216,3,[0,3,4],false):=mkSlice (w:=6) QP Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem YH:SliceProp true QE Qz (17294086455919964160,3,[0,1,4],false):=mkSlice (w:=12) QP Qv Qx (by decide+kernel)
def TP:L SliceD:=[(18374966859414961920,5,[0,1,2,4],false),(12297829382473034410,4,[1,4,2,3],false),(14757395258967641292,4,[0,3,2,4],false),(17361641481138401520,4,[0,1,3,4],false),(13889313184910721216,3,[0,3,4],false),(17294086455919964160,3,[0,1,4],false)]
theorem Vn:∀ s ∈ TP,SliceProp true QE Qz s:=fun s h=>by unfold TP at h;rcases List.mem_cons.mp h with rfl|h;exact YC;rcases List.mem_cons.mp h with rfl|h;exact YD;rcases List.mem_cons.mp h with rfl|h;exact YE;rcases List.mem_cons.mp h with rfl|h;exact YF;rcases List.mem_cons.mp h with rfl|h;exact YG;rcases List.mem_cons.mp h with rfl|h;exact YH;cases h
def ACE:L (Nat×L N3):=[(0,[]),(2,[]),(1,[]),(3,[]),(4,[]),(5,[])]
def SX:Tabs:=(ACE.map (mkCut true TP),[],[[]],[11,14,15,19,21,23,27,29,31],[0,1,2,3,4,5,6,7,8,9,10,12,13,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem AAJ:TabsP true QE Qz SX:=mkTabsP (cutsGood Vn (by decide+kernel)) (by decide+kernel)
def AAH:LN:=[2048,16384,32768,524288,2097152,8388608,134217728,536870912,2147483648]
def AAI:LN:=[1,2,4,8,16,32,64,128,256,512,1024,4096,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def Yu:=toC16 SX.cuts
def Yv:=toC16 (SX.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Si:DagCfg true QE Qz Wj SX 6 6 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) AAH AAI Yu Yv:=mkDagCfg QP AAJ (by decide+kernel)
def TO:L LN:=[[0,1,3,2,4,7,6,8,15,5,9,10,11,12,13,14],[17,16,18,19,20]]
def Sj:=[Az::AD::JY,F7::Ix,AD::BL::JY,OU,DO::Ix,GS::IS,Fn::Ix,Fw::Ix,0x7070707070707070::IS,BV::Je,Fz::It,[A,I,Bh,C,D],A::EC::Jl,MF,[A,E,C,D,W]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yx:LevelN true Qz 4 Sj:=levelStep_fast (nl:=0) (nx:=[]) (decHints TO 4 [0x404]) Si (LevelN_nil true Qz 3) rfl rfl (by decide+kernel)
def YI:=toC16 Sj
theorem YA:15=Sj.length:=rfl
def Sk:=[Az::Io,By::Io,O1,AD::Ix,BV::Io,BC::Io,BL::Io,IT,A::Bh::It,J1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yy:LevelN true Qz 5 Sk:=levelStep_fast (nl:=15) (nx:=YI) (decHints TO 40 [0x7007b596b30568b2,0x59b001873b084b26,0xa15b2b01b215b41,0x90b]) Si Yx YA rfl (by decide+kernel)
def YJ:=toC16 Sk
theorem YB:10=Sk.length:=rfl
def Yw:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Yz:LevelN true Qz 6 Yw:=levelStep_fast (nl:=10) (nx:=YJ) (decHints TO 36 [0x32b1e03231b3110b,0x514b1e03b0121436,0xa1e027281e01]) Si Yy YB rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACF:LowN true QE Qz 7:=lowSearch QP Yz (by decide+kernel)
def Q1:Nat:=9838292058921017984
def Rt:LN:=[0,1,2,3,4]
def Wk:L N3:=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem SY:baseOK Q1 Rt Wk=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem YP:SliceProp true Rt Q1 (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) SY Rx T1 (by decide+kernel)
def TQ:L SliceD:=[(12297829382473034410,5,[1,2,3,4],false)]
theorem Vo:∀ s ∈ TQ,SliceProp true Rt Q1 s:=fun s h=>by unfold TQ at h;rcases List.mem_cons.mp h with rfl|h;exact YP;cases h
def ACG:L (Nat×L N3):=[(0,[])]
def SZ:Tabs:=(ACG.map (mkCut true TQ),[],[[]],[7,9,13,15,19,23,27,31],[0,1,2,3,4,5,6,8,10,11,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem AAM:TabsP true Rt Q1 SZ:=mkTabsP (cutsGood Vo (by decide+kernel)) (by decide+kernel)
def AAK:LN:=[128,512,8192,32768,524288,8388608,134217728,2147483648]
def AAL:LN:=[1,2,4,8,16,32,64,256,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def YK:=toC16 SZ.cuts
def YL:=toC16 (SZ.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem YM:DagCfg true Rt Q1 Wk SZ 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) AAK AAL YK YL:=mkDagCfg SY AAM (by decide+kernel)
def ACI:L LN:=[[0]]
def YN:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YO:LevelN true Q1 5 YN:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACI 2 [0xde0]) YM (LevelN_nil true Q1 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACH:LowN true Rt Q1 6:=lowSearch SY YO (by decide+kernel)
def Qp:Nat:=12299036620470809764
def Qu:LN:=[0,1,2,3,4]
def Wl:L N3:=[(0,2,3),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem Qw:baseOK Qp Qu Wl=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Y4:SliceProp true Qu Qp (14757395258967641292,7,[3,4,2,0],true):=mkSlice (w:=2) Qw QM Tx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Y5:SliceProp true Qu Qp (6148914691236517205,5,[1,3,2,4],false):=mkSlice (w:=0) Qw Q7 TE (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Y6:SliceProp true Qu Qp (1085102592571150095,5,[4,0,1,3],false):=mkSlice (w:=0) Qw SB AB9 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Y7:SliceProp true Qu Qp (281470681808895,5,[2,3,1,0],false):=mkSlice (w:=0) Qw Rx T1 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Y8:SliceProp true Qu Qp (3689348814741910323,4,[0,2,3,4],false):=mkSlice (w:=0) Qw Tl VA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Y9:SliceProp true Qu Qp (868082074056920076,4,[3,0,4],true):=mkSlice (w:=2) Qw Rf Sr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Za:SliceProp true Qu Qp (57421771435671756,4,[2,4,0],true):=mkSlice (w:=2) Qw QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Zb:SliceProp true Qu Qp (14699973487531969536,4,[4,2,0],true):=mkSlice (w:=10) Qw QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Zc:SliceProp true Qu Qp (1080880403494997760,4,[0,4,1],false):=mkSlice (w:=8) Qw QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Zd:SliceProp true Qu Qp (225176545447116,4,[0,3,2],true):=mkSlice (w:=2) Qw QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vq:SliceProp true Qu Qp (1095216660735,4,[0,2,1],false):=mkSlice (w:=0) Qw QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vr:SliceProp true Qu Qp (4919131752989213764,3,[4,2,3],true):=mkSlice (w:=2) Qw Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vs:SliceProp true Qu Qp (3674993371882992384,3,[0,2,4],false):=mkSlice (w:=8) Qw Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vt:SliceProp true Qu Qp (4222189076152335,3,[4,1,0],false):=mkSlice (w:=0) Qw Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Vu:SliceProp true Qu Qp (93823560602965,3,[3,1,2],false):=mkSlice (w:=0) Qw Qv Qx (by decide+kernel)
def TR:L SliceD:=[(14757395258967641292,7,[3,4,2,0],true),(6148914691236517205,5,[1,3,2,4],false),(1085102592571150095,5,[4,0,1,3],false),(281470681808895,5,[2,3,1,0],false),(3689348814741910323,4,[0,2,3,4],false),(868082074056920076,4,[3,0,4],true),(57421771435671756,4,[2,4,0],true),(14699973487531969536,4,[4,2,0],true),(1080880403494997760,4,[0,4,1],false),(225176545447116,4,[0,3,2],true),(1095216660735,4,[0,2,1],false),(4919131752989213764,3,[4,2,3],true),(3674993371882992384,3,[0,2,4],false),(4222189076152335,3,[4,1,0],false),(93823560602965,3,[3,1,2],false)]
set_option maxHeartbeats 0 in
theorem Vp:∀ s ∈ TR,SliceProp true Qu Qp s:=fun s h=>by unfold TR at h;rcases List.mem_cons.mp h with rfl|h;exact Y4;rcases List.mem_cons.mp h with rfl|h;exact Y5;rcases List.mem_cons.mp h with rfl|h;exact Y6;rcases List.mem_cons.mp h with rfl|h;exact Y7;rcases List.mem_cons.mp h with rfl|h;exact Y8;rcases List.mem_cons.mp h with rfl|h;exact Y9;rcases List.mem_cons.mp h with rfl|h;exact Za;rcases List.mem_cons.mp h with rfl|h;exact Zb;rcases List.mem_cons.mp h with rfl|h;exact Zc;rcases List.mem_cons.mp h with rfl|h;exact Zd;rcases List.mem_cons.mp h with rfl|h;exact Vq;rcases List.mem_cons.mp h with rfl|h;exact Vr;rcases List.mem_cons.mp h with rfl|h;exact Vs;rcases List.mem_cons.mp h with rfl|h;exact Vt;rcases List.mem_cons.mp h with rfl|h;exact Vu;cases h
def ACJ:L (Nat×L N3):=[(1,[]),(2,[]),(8,[]),(5,[]),(6,[]),(7,[]),(3,[]),(4,[]),(10,[]),(9,[]),(0,[]),(12,[]),(11,[]),(14,[]),(1,[(2,0,2)]),(10,[(3,1,2)]),(8,[(3,0,2)]),(13,[]),(1,[(2,1,3)]),(0,[(1,2,3)]),(5,[(2,0,1)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2)]),(10,[(3,0,2)]),(5,[(1,0,1)]),(0,[(1,1,3)]),(0,[(1,1,2),(1,1,3)]),(6,[(3,1,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(1,3,2),(2,4,1)]),(0,[(3,2,3)]),(8,[(1,0,2)]),(0,[(3,1,3)]),(0,[(1,2,1),(0,0,4)]),(0,[(1,2,3),(2,0,3)]),(0,[(1,3,2),(1,4,1)]),(6,[(1,0,1)]),(7,[(1,0,1)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,2,1),(3,3,4)]),(5,[(0,0,2)]),(8,[(3,1,2)]),(0,[(2,3,1),(1,4,2)]),(0,[(1,3,0),(1,2,1),(0,4,5)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,2,1),(3,0,4)]),(9,[(1,0,1)]),(0,[(1,0,3),(1,2,3)]),(5,[(3,0,2)]),(8,[(1,1,2)]),(9,[(3,0,1)]),(0,[(1,1,3),(1,0,3)]),(0,[(1,1,3),(2,0,3)]),(0,[(1,3,1),(3,2,4)]),(0,[(2,3,2),(1,4,1)]),(5,[(1,1,0),(0,3,2)]),(0,[(3,3,0),(1,2,1),(3,4,5)])]
def S0:Tabs:=(ACJ.map (mkCut true TR),[],[[]],[2,7,10,12,14,15,18,19,25,27,31],[3,4,6,8,9,11,16,22,26,28,30])
set_option maxHeartbeats 0 in
theorem AAP:TabsP true Qu Qp S0:=mkTabsP (cutsGood Vp (by decide+kernel)) (by decide+kernel)
def AAN:LN:=[4,128,1024,4096,16384,32768,262144,524288,33554432,134217728,2147483648]
def AAO:LN:=[8,16,64,256,512,2048,65536,4194304,67108864,268435456,1073741824]
def YQ:=toC16 S0.cuts
def YR:=toC16 (S0.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem QC:DagCfg true Qu Qp Wl S0 58 58 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) AAN AAO YQ YR:=mkDagCfg Qw AAP (by decide+kernel)
def Q2:L LN:=[[2,0,4,3,1,5,8,6,9,11,7,12,13,15,14,16],[10,17,18,19,21,23,20,22,432,25,68,26,58,69,71,73],[168,67,70,74,77,24,61,62,63,64,72,76,78,80,136,143],[184,196,28,29,30,60,75,81,105,130,31,32,79,82,85,118],[119,120,121,122,123,131,135,172,34,35,59,66,83,106,107,108],[112,127,137,166,169,170,171,179,183,185,187,195,208,228,232,266],[36,37,65,84,90,97,110,116,117,128,132,139,141,144,146,147],[149,150,151,152,154,155,162,175,177,180,190,192,198,200,202,210],[215,222,225,243,246,27,33,38,39,40,89,96,98,99,100,102],[109,111,113,115,124,125,126,129,133,134,148,153,156,158,176,197],[201,204,206,207,211,212,213,214,216,220,223,226,227,229,233,240],[242,248,42,43,44,86,87,88,91,92,93,95,101,104,114,138],[142,157,159,160,161,163,164,165,167,178,181,182,186,188,189,193],[194,199,203,209,217,218,224,230,231,235,237,241,244,245,247,250],[254,255,256,259,271,286,350,376,392,45,46,94,103,140,174,191],[205,219,221,234,236,238,239,252,253,258,260,262,263,264,265,267],[268,270,273,321,356,380,441,41,47,48,145]]
def Sl:=[[Au,AM,Bo]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YT:LevelN true Qp 2 Sl:=levelStep_fast (nl:=0) (nx:=[]) (decHints Q2 0 []) QC (LevelN_nil true Qp 1) rfl rfl (by decide+kernel)
def Ze:=toC16 Sl
theorem YZ:1=Sl.length:=rfl
def Sm:=[[F8,Gb,A,C],[0xff0c0000ff0c,Dn,A,AZ],[A2,DK,A,CZ],[A2,Dn,A,AZ],[DK,A,Ch,Bo],[DK,A,Bo,D],[C2,A5,C,C0],[O,Gn,A,D],[Gy,Au,A,N],[Au,Em,A,N],[Au,AM,Ao,N],[Au,Bl,AH,D],[Au,A,Bo,D],[Au,A5,F,N],[R,AM,A,Bo],[R,A,Bo,Aq],[X,AM,C,Bo],[X,A,AZ,AP],[X,A5,S,N],[An,Bg,Aq,N],[AM,E,As,Bo],[A,Bg,Bo,D],[A,AJ,D7,D],[A,F,H4,N],[A5,AJ,S,D],[C9,Bg,D,N]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YU:LevelN true Qp 3 Sm:=levelStep_fast (nl:=1) (nx:=Ze) (decHints Q2 6 [0x2e1c4bac6230df]) QC YT YZ rfl (by decide+kernel)
def Zf:=toC16 Sm
theorem Y0:26=Sm.length:=rfl
def Sn:=[[Dj,R,A,AH,D],[Az,A,E,C,D7],[Az,BY,E,C,AQ],[Am,Au,An,A,D],Am::En::K4,Ee::E6::KE,Ee::Au::K4,[F8,A,E,C,CK],A7::Cm::Nq,A7::Au::Nr,A7::R::Nr,[A7,A,E,C,AH],[A7,A,E,C,EP],[A7,A,E,F,AZ],[AD,C2,A,C,C0],AD::Au::Nr,[AD,X,A,S,N],[AD,A,Bg,F,N],[AD,A,C,FR,F],[AD,A,AJ,S,D],[A2,E0,A,C],[A2,Cm,A,C],[A2,X,AM,C,Ao],[A2,X,A5,C,F],[A2,X,A5,C,Ao],[A2,A,E,AZ],[A2,A,E,CZ],0x4040400040404::O2,[DK,A,Ch,Ao,CZ],[DK,A,Ao,CZ,D],[Dn,A,Cz,AZ,D],[Dn,A,Ao,AZ,D],[C2,X,A5,C,D],Gb::A::MP,[0x440c4c00440c4c,A,C,Bo,D],[Gc,X,AV,C,D],0xaeaeae00aeaeae::Iv,[Cm,A,BY,C,D],[Cm,A,C,AP],[O,X,A,AZ,D],[O,An,A,AJ,D],[O,A,Dd,AJ,D],[O,A,AJ,AQ,D],Gl::O3,Gn::Iv,[Go,R,A,BO,D],[Gq,A,E,F,N],[Ai,Au,A,D,N],[Ai,R,AM,A,N],[Ai,R,A,Aq,N],[Ai,X,AV,C,D],[Ai,X,Bl,C,D],[Ai,Bl,E,C,Aq],[Ai,A,Bg,D,N],0xff0afa00ff0afa::Ix,0xffaafa00ffaafa::Ix,Gy::Au::KE,Au::Gz::K4,Au::Em::KE,Au::G0::KE,[Au,An,A,D,N],Au::AM::Nr,Au::AM::Jm,Au::AV::Ir,Au::AV::I8,Au::Bl::I8,[Au,A,C,Dd,D],Au::A::J4,[Au,A,C,EP,D],Au::A::LD,[Au,A,Dz,F,N],[Au,A,HV,F,N],[Au,A,EO,F,D],Au::A::NP,Au::A::LI,Au::O2,[Au,A,F,D8,N],Au::A::J2,Au::A::NQ,Au::O4,Gz::A::KW,[Em,A,E,As,N],0x505fafa0505fafa::Is,[Bt,R,A,AH,D],GD::R::K4,En::Ki,[R,An,A,Aq,N],R::0x55005d0c55005d0c::KE,[R,AM,A,Ao,N],R::AV::J2,[R,Bl,A,AH,D],R::Bl::J2,[R,A,Hi,F,N],[R,A,A5,F,N],[R,A,CH,C,D],[R,A,CH,D,N],[R,A,C9,D,N],R::A::MP,[R,A,BO,Ao,D],[R,A,AH,Aq,N],[R,A,F,Dg,N],[R,A,F,D,0xfffff8f8fffff8f8],[R,A,F,D8,N],[R,A,F,Ig,N],[R,A,F,D9,N],[R,A,Bo,D],[R,A,Bo,D,N],[R,A,CK,D,N],[R,A,Ao,Aq,N],0xf0404040f040404::Iv,Es::Jd,Es::Ki,Fv::Jd,[X,Bf,AM,F,N],X::Bf::LD,[X,0x5151505051515050,EO,F,D],[X,G5,AV,C,D],[X,An,AV,C,D],[X,An,A,C,FY],[X,An,A,C,AP],[X,An,A,C,EU],[X,AM,C,F,Dh],[X,AM,C,Ao,N],X::Et::Ir,[X,Et,C,F,AP],X::AV::J4,X::AV::Ir,X::AV::Jm,[X,Hf,C,F,AP],X::Bl::J4,[X,A,CH,C,D],[X,A,C9,C,D],[X,A,C,AQ,AP],[X,A,C,Bo,D],X::A::MP,[X,A,C,D7,D],[X,A5,C,F,C0],[X,A5,C,F,N],X::A5::Jm,[X,A5,C,S,D],G2::A::J4,Bf::AM::Kl,[Bf,A,CH,E,D],[An,Cq,A,D,N],[An,Eu,A,AJ,D],[An,A,Bg,D,N],[An,A,ED,C,D],[An,A,E,As,EU],[An,A,AJ,CV,D],[An,A,AJ,S,D],[An,Bg,C,D,Aq],CG::A::Kl,CG::E::J2,AM::Cq::Nr,[AM,A,Bg,F,N],[AM,A,E,C,Bo],[AM,E,As,Ao,N],[AM,C,AJ,Ao,D],AV::C9::Jl,AV::O5,AV::Dw::Ir,AV::FE::Ir,AV::E::MP,AV::C::Kl,0x55555a5a55555a5a::It,Cq::A::LD,Cq::A::LI,Cq::A::J2,Bl::C9::Jl,Bl::E::MP,[Bl,E,As,AH,D],[A,A5,E,S,N],A::Hj::Ir,A::Hj::Km,[A,BY,E,AZ,D],A::BY::Kl,A::0xaaff0050aaff0050::Jl,[A,0xaaff00f0aaff00f0,E,C,AP],[A,CH,E,C,EU],[A,CH,E,C,Aq],[A,CH,E,As,D],A::Bg::LD,A::Bg::NP,A::Bg::LI,A::Bg::Km,A::Bg::J2,A::Bg::NQ,A::Dv::J4,A::Ah::J2,A::FE::J4,[A,E,C,0xff00fa0aff00fa0a,D],[A,E,C,0xff0afa0aff0afa0a,D],[A,E,C,Dg,AP],[A,E,C,Bo,Aq],[A,E,C,0xfffaaafafffaaafa,D],[A,E,As,Bo,D],[A,E,Ch,Bo,CZ],[A,E,Bo,CZ,D],[A,E,AZ,AP],[A,C,0xf0f4f4f4f0f4f4f4,F,D],[A,C,AJ,AH,D],[A,C,FR,AQ,F],[A,C,0xfefe0404fefe0404,F,D],[A,C,F,H4,D],A::Cv::Kl,[A,Dd,EN,AJ,D],[A,Dd,AJ,S,D],A::0xf404f404f404f404::Kl,A::EN::Kl,[A,AJ,CV,F,D],A::AJ::Km,[A,F,AZ,0xfff4f4f4fff4f4f4,D],A5::O5,A5::Nd,A5::C::Kl,[BY,E,C,Dg,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tt:LevelN true Qp 4 Sn:=levelStep_fast (nl:=26) (nx:=Zf) (decHints Q2 149 [0xd20f90d3c6ec1c92,0xb9a4f91b977f91b2,0x1b1b0066bca4f0e1,0xdcccad230dfadc4f,0x1c2ec1bbc6bf0fad,0x72f2dbd96b962fdc,0x6c4b301fac11f72f,0xb2ccd01f6c2cfbfb,0xcfcfb9c26c03c7cf,0x306b11f2b3c2b002,0x30dfdcc4f7c10f2b,0x2b0e0fc4c830df8,0x4b7cbd92c8cfb84c,0xd20f1b0d3cec2d8c,0xfbfc1d8c99c9c4b0,0x910f9c396b0d2c1d,0x62f0dc00cc7c1d4c,0xf3c0e9cd996b6bbd,32]) QC YU Y0 rfl (by decide+kernel)
def Tv:=toC16 Sn
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tu:216=Sn.length:=by decide+kernel
def Sv:=[Dj::O6,Dj::NR,Dj::AV::It,Dj::La,EX::R::Jd,EZ::MQ,EZ::Jb,[0x550000005500,A2,A,E,C,Ao],0xaa0a0000aa0a::KF,Az::Am::R::K4,Az::AD::R::Nq,[Az,AD,A,E,C,S],Az::Ck::Is,Az::O::O3,Az::O6,[Az,R,A,C,AQ,F],Az::NR,Az::CG::It,Az::AV::It,Az::I9,Az::A::Cr::Ir,Az::KF,Az::OV,Az::BY::It,0xaafa0000aafa::Io,Am::Au::X::K4,Am::Au::A::KW,Am::Au::K4,[Am,R,An,A,D],[Am,R,A,F,D,Aq],Am::MQ,Am::X::A::KW,[Am,An,A,E,As,D],Am::A::Dw::Ir,Am::MN,Ee::JS,Ee::Jb,A7::AD::Is,A7::Au::Iv,A7::E9::Is,A7::Lx,A7::Ak::Is,A7::JS,A7::Ns,A7::AM::Is,A7::A::ED::Ir,[A7,A,E,C,AQ,F],A7::Io,A7::KO,A7::Jr,[A7,A,E,C,F,Bs],A7::Ko,A7::A::Nd,AD::C2::O7,AD::Au::Iv,AD::R::Nr,[AD,X,A,C,F,C0],[AD,X,A,C,F,N],AD::X::L6,[AD,X,A,C,S,D],AD::L7,AD::A::O5,[AD,A,Dw,C,F],[AD,A,E,C,B5,F],AD::A::Nd,[AD,A,E,S,N],AD::Jb,0xff440000ff44::JS,A2::X::Nq,A2::JS,[A2,X,A,C,Ao],A2::X::L6,A2::An::JY,[A2,AM,A,E,C,Ao],A2::A::A5::I1,[A2,A,A5,E,C,Ao],A2::O3,A2::KO,[A2,A,E,C,Ch],[A2,A,E,C,Ao,Aq],Ck::JS,Dn::Iv,Dn::O2,C2::MQ,C2::Ne,0x44444400444444::Iv,[E0,A,C,Ch,Ao],E0::L6,Gc::O8,Cm::O::KE,Cm::NS,Cm::L6,O::MQ,[O,X,A,C,AQ,D],O::X::Ki,[O,A,E,C,Dg,D],O::A::E::J2,[O,A,E,AZ,D],O::A::Kl,Gl::Io,E5::X::K4,E6::O7,[E6,A,C,AJ,D],[Go,A,E,C,BO,D],Gq::Io,[Ai,R,A,D,N],Ai::O7,[Ai,X,A,C,D,N],[Ai,AM,A,E,C,N],Ai::O8,Ai::Bl::Ix,Ai::Nf,Ai::Ng,[Ai,A,E,C,Aq,N],[Ai,A,E,As,D,N],Gt::Nf,Gt::Ng,Au::GB::Iv,Au::E9::Iv,Au::R::Jd,Au::NR,Au::Ak::Iv,Au::MQ,Au::X::Ki,[Au,An,A,C,As,D],Au::An::Iv,Au::Jd,Au::AM::Iv,Au::A::Hl::Ir,Au::Jb,[Au,A,C,HT,F,D],[Au,A,C,Dz,F,D],Au::A::O9,[Au,A,C,HV,F,D],Au::A::Ly,Au::Nh,Au::Ne,Au::A::IQ,Au::A::KG,Au::A::KQ,Au::L6,Au::A::AJ::KW,Au::A::Kl,Au::A::LL,Au::Ki,E8::A::C::NT,E8::Iv,E8::A::NT,0x404444404044444::Iv,0x404cccc0404cccc::NS,0x40c040c040c040c::Iv,[GA,A,C,FQ,F,D],GA::Iv,0x4cc04cc04cc04cc::NS,[Em,A,E,C,As,D],GC::NR,0x80c080c080c080c::R::Jd,Bt::NR,Bt::AV::It,Bt::La,Bt::A5::It,GD::Io,0xa0aff0a0a0aff0a::Io,En::A::NO,En::Iv,[R,Ak,A,C,F,Aq],R::Fe::Iv,[R,An,A,C,As,D],[R,An,A,C,D,Aq],[R,An,A,C,D,N],[R,An,A,D,N],R::Fw::KE,[R,AM,A,C,F,N],R::AM::L6,R::AM::Nr,R::AV::Iv,R::AV::Ki,R::Bl::Ki,R::A::0xaaaaaeaeaaaaaeae::Ir,R::A::O4,R::A::0xaeaaaeaaaeaaaeaa::Ir,R::A::0xaeaeaaaaaeaeaaaa::Ir,R::A::Ex::Ir,R::A::NO,[R,A,C,HS,D],R::A::C::LD,[R,A,C,0xf700f700f700f700,D],R::A::C::NT,[R,A,C,H1,D],R::A::J4,R::A::C::LI,[R,A,C,0xff00f300ff00f300,D],[R,A,C,F,Dg,D],R::Nh,[R,A,C,F,D,Ig],[R,A,C,F,D,D9],R::A::KQ,R::A::Pa,[R,A,C,Ao,D,Aq],R::A::LD,R::A::NT,R::A::LL,R::A::NP,R::A::LI,R::O2,[R,A,F,D,Aq,N],[R,A,F,D,N,Bs],R::A::J2,R::A::NQ,DO::O7,Ak::Jb,0xf0f04040f0f0404::JS,Fu::MQ,Fu::X::Ki,0x4040f0f04040f0f0::X::K4,GZ::Jb,G0::O7,Es::A::BY::Ir,Es::Iv,G1::Jb,Fv::A::CS::Ir,Fv::Iv,X::Bf::AM::Ir,X::Bf::Ki,X::An::Eu::KE,[X,An,A,C,CV,D],[X,An,A,C,S,D],[X,An,A,C,D,N],X::An::Jm,X::CG::Iv,[X,AM,A,C,F,N],X::AM::Jm,X::AV::Iv,X::AV::Ir,X::AV::KG,X::Bl::KG,X::A::CS::Ir,X::A::O4,X::A::BY::Ir,[X,A,0xb0f0b0f0b0f0b0f0,F,D],[X,A,C,0xf0f0f4f4f0f0f4f4,F,D],[X,A,C,Cv,F,D],[X,A,C,Dd,D],[X,A,C,EN,F,D],[X,A,C,0xf4f4f0f0f4f4f0f0,F,D],[X,A,C,CV,F,D],X::A::C::LD,[X,A,C,FQ,F,D],[X,A,C,EO,F,D],[X,A,C,AQ,F,C0],X::A::C::NP,X::A::J4,X::A::C::LI,[X,A,C,F,CW],[X,A,C,F,Ch],[X,A,C,F,0xffbb0000ffbb0000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Un:LevelN true Qp 5 Sv:=levelStep_fast (nl:=216) (nx:=Tv) (decHints Q2 1306 [0x1cb3f2b04d39551f,0xf1c67f3af26bf64f,0x1b9330df330df2fc,0x2b902b0cc360936,0xff0fad918f90f0f9,0xc2b04d32b0995075,0x2b0a320a3a9f0980,0xf30b1a3ad0046093,0xbc4b339b385f3348,0xb0c00bcbb2b0bb0,0xccca0bbc30bbca1f,0x38900bdcec0bec3c,0x66f238fb4a32bf6c,0x12cfb11a33c01f93,0x1ffc8292f6c9207c,0x44082b73f334c3b7,0x59f02b2b002b4cbd,0x16d8c7b4c302ffc5,0x6cfbd8c9c49f46f8,0xaf9ab990d887bab1,0x62f4406627f704c9,0xb011df0706b6b08c,0x1b57bcd189c30cf0,0xb124b57b55994b55,0xb0e51b7b20f1bab7,0x6d4b557b4b4b5994,0x55000e67b1b2d7b1,0x6606cd2d6007b500,0x61b51b55006620f,0x10011f6010f60e50,0x61b51b551e00e6,0x1b10082f601d60e5,0xe8290e292a22ac9f,0x4f0e2c7f30fd9f20,0x1b36f288286b1e2f,0xa101df22fc68a4f2,0x5977f91b2892290e,0xf921d56577f66565,0x1d61e577f5655977,0x8f929252f7fd6f2,0x52a2665505f65225,0x61e56b22929201f7,0xf15f1bd3f5c0b10f,0x891fa2f935ff3f49,0xb94f094afcbf7cf2,0x2007af6021e032f1,0x933cf3337f6b2a2f,0xa3935f925f15f933,0xe525521b3e318f41,0xb4b990b0b90b90b2,0xc0b99550b0b4b4b0,0xe093f28f4a31bf2d,0xdf130dfdd65f2b1,0x539f0021f31f5513,0x1f41f55fdd294b2e,0x9507f0641fd6f202,0x1fb2f67fb2f55f06,0xfbb0b61f4b26dd03,0x30bbb9b1e380b888,0xb0b3bbb920bbb0b8,0xf60f361fbc40f990,0xf5995f3d2f93ed50,0xbacc2f9e2f33bfb,0xdf38f9c5f3eda4b2,0xbe5fa0f3d5fa501,0xa5f3370f3bb0f0b3,0x3b0b93b99b5f70f9,0x4b3d9960f3b93b4b,0xc0b90b0b9a93e399,0x5fe5f333b6ce2f3e,0x50fb0f40f3ded0bc,0xddf2f4ca0f80f90f,0xe8993b98a0e3833,0x2b2b80e3b883b3b9,0x22e381b91e32b0e8,0x1e392332b2b0e292,0xb09b03fc2f203329,0x9b30e2878f898f2,0xaf299f13f88b3f2b,0x2126cf13f29f0df2,0x3b90ba0e30b0158f,0x12f3b2bb0c99cc4d,0xb40f79f0083f223f,0x3f06f0e2b00222bb,0x82200223b3b002b2,0xf3333f016f60f448,0xf63f82b80c850fa6,0xf02870f21f2b2b33,0x90f8343f4802b80,0x1f203af5f53f842b,0x23a73f20058f427,0x2b0e023b3ba32b3a,0x2b2b220022a3b020,0xf2b2b00223b3ba38,0xa3f13f02202a5fcc,0xa1e2accf1e02b022,0x26f2a32b2b0e296,0xf478f98f40b88fa0,0x1fbbf81f0e4024b3,0x421bf22b2b16f336,0x2280e3b38833b3b4,0xf47f8fb89b32b844,0xb0826f2b038383a0,0x2bf2f0af02b0e082,0x8f2bc8f222bccf2b,0x57f2e02b1cf5f2b6,0xe02020322320d5f,0x3b0f84ffb02b8442,0xb43f53f8823f81f3,0x3d1af4431f68f2b2,0x33f81f02b52acac,0x4b1b21e0a8fb8f0e,0x9b9be0f3b0b4e322,0x25525342f0b0b1e3,0x35c537f33d2f0b1e,0x4b0e391f5c50e3a3,0xc1f5d69f8a1f91e3,0xb1b1f4b9bb1fc0f,0xf76f1be8f4b34f5c,0xb25c3f129f240f86,0x9f551b2114b0e294,0xf251e3fb1f50f518,0x6d24b1b0b0b60f54,0xe1f522d1b1be3f11,0x7f3bf70f7bf33c3f,0x5d90f41fd1f180ff,0x17b26d4b3355ff1f,0xf3a291e31537f335,0xf0e252295f0b220c,0x1f14cf523a293a42,0xed0b1233525dc0f6,0xebf22531ba0fa313,0x1ff2f0e204f22a5f,0xb55381b51e35d1ff,0x8854b1b54b1b8894,0x4b1b5a855a4b5585,0x85885]) QC Tt Tu rfl (by decide+kernel)
def Sw:=[X::A::C::Km,[X,A,C,F,D,FY],[X,A,C,F,D,AP],X::Nh,[X,A,C,F,D,0xffff4040ffff4040],[X,A,C,F,D,Dh],[X,A,C,F,D,0xffffb0b0ffffb0b0],X::A::KQ,[X,A,C,F,FY],[X,A,C,F,AP],X::A::Pa,[X,A,C,Ch,Ao],X::A::C::NQ,[X,A,C,0xffbbff00ffbbff00,D],[X,A,C,BH,D],[X,A,EN,F,D],X::A::LL,[X,A,EO,F,D],X::O2,[X,A,F,S,D,N],X::O4,G2::A::KG,0x4444f4f44444f4f4::Iv,0x44f444f444f444f4::Iv,0x4c0c4c0c4c0c4c0c::Jd,[Bf,An,A,E,D,N],[Bf,AM,A,E,F,N],Bf::A::E::LD,Bf::A::E::LI,Bf::A::E::J2,Bf::A::Kl,G5::O8,An::O8,An::Cq::KE,[An,Eu,A,E,As,D],An::A::CS::Jl,An::A::BY::Jl,An::L7,[An,A,Bg,C,D],[An,A,Ah,C,D],[An,A,Cr,C,D],[An,A,E,C,D,Dh],An::Ng,[An,A,E,C,AP],[An,A,E,C,EU],[An,A,E,C,Aq,N],[An,A,E,CV,As,D],[An,A,E,As,D,N],An::Jb,[An,A,C,AJ,D],CG::Pb,CG::OW,AM::Cq::Iv,AM::L7,[AM,A,E,C,F,Dh],[AM,A,E,C,Ao,N],AM::A::Nd,AM::Jb,AM::E::O9,Et::Io,Et::KF,AV::La,AV::Io,AV::Ko,AV::E::I4,AV::OW,AV::E::KQ,AV::E::Pa,AV::E::LL,Cq::A::IQ,Cq::Ki,Hf::KF,Bl::La,Bl::E::KQ,Bl::E::Pa,Bl::E::LL,[A,Hi,E,C,F,N],[A,A5,E,C,F,N],A::A5::E::Jm,[A,A5,E,C,S,D],A::0xaaaafffaaaaafffa::It,[A,BY,E,C,AQ,D],A::BY::E::I8,A::CH::Jl,A::CH::OF,A::C9::Jl,A::C9::OF,A::Bg::Ly,A::Bg::IQ,A::Bg::Jm,A::Bg::I8,A::Dv::KG,A::Ah::IQ,A::Ah::I8,A::ED::I4,A::ED::Ir,A::Cr::IQ,[A,Dw,C,AQ,F],A::Dw::KG,A::0xcccc8c8ccccc8c8c::IQ,A::FE::KG,A::0xcccccc88cccccc88::IQ,[A,E,C,B5,AQ,F],[A,E,C,BO,Ao,D],[A,E,C,Dz,F,Bs],[A,E,C,0xfafa00fafafa00fa,F,D],[A,E,C,As,AH,D],[A,E,C,As,EP,D],[A,E,C,0xfafafffafafafffa,F,D],[A,E,C,AQ,AP],[A,E,C,0xff005000ff005000,D,Dh],[A,E,C,AH,D,Bs],[A,E,C,AH,Aq,N],[A,E,C,EP,D,Bs],[A,E,C,F,Dg,N],[A,E,C,F,Ie,D],[A,E,C,F,D,0xffff5550ffff5550],[A,E,C,F,D,Ij],A::E::KQ,[A,E,C,F,AP,Aq],[A,E,C,F,AP,Ij],[A,E,C,F,D9,N],[A,E,C,F,Dh,Aq],[A,E,C,Bo,D],[A,E,C,Bo,D,N],A::E::MP,[A,E,C,CK,D,N],[A,E,C,Ao,D,Bs],[A,E,C,Ao,Aq,N],[A,E,C,D7,D],A::E::B5::I8,A::E::CV::KW,A::E::BO::KW,[A,E,Dz,As,F,N],A::E::As::NP,A::E::As::LI,A::E::As::Km,A::E::As::J2,A::E::As::NQ,[A,E,F,AZ,Ie,D],[A,E,F,S,Aq,N],[A,E,Ch,Ao,CZ],[A,E,Ao,AZ,D],[A,E,Ao,CZ,D],A::C::Dd::Kl,[A,C,Dd,AJ,D],[A,C,0xf444f444f444f444,F,D],A::C::0xf4f40000f4f40000::Kl,[A,C,0xf4f44444f4f44444,F,D],A::C::AJ::KW,[A,C,AJ,AQ,F,D],[A,C,AJ,F,D,Aq],A::C::AJ::I8,[A,C,AJ,Ao,D],[A,C,FR,F,D],[A,C,F,0xff444444ff444444,D],A::AJ::KW,[A,AJ,F,S,D],CS::OW,A5::E::I4,BY::OW,Ex::E::I4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uo:LevelN true Qp 5 Sw:=levelStep_fast (nl:=216) (nx:=Tv) (decHints Q2 827 [0xf12a2f2a0bd5f5cf,0x1525dc1f355f3ff8,0xe336f5a4b0e525d8,0xf3309f19fd3f5591,0x91b94b5511b0f5f3,0x54b1b1b50e1b4b1b,0xbfe1f1e3f4b3d51b,0x35525885590b0e54,0xa22a42f22381b51e,0xed0b8819b2992296,0x80e0bda0df0b8866,0x21b30fd01df22ab8,0x11df3328c28a2f2,0xb26dab59f92f271f,0x81b2ab02f246fcd7,0xb30e0b30b1e3914f,0x5c50b5592e34b0b0,0x96f24f56f02b2e02,0x174fb9fc0ff6fb1f,0xb69f0e0b390b30b3,0xc3f023bfe6f00b0,0x25bf056f1e03b3b0,0xb00f00f5c20a1f20,0x223b12f3bbbbb3b3,0xe02b005c500bb79f,0xe028bf200a1fbb0,0x61e0d3f5e9f60055,0x5bfe8fbb9bf600bb,0x1abf12123ff9f0e0,0x15f86f4b34cf140f,0x221e0b34f76f0b4b,0x6f44f06b44f00b3b,0x1fa6f3b3bbf96f4f,0xc6fb6f33fc6fe3fc,0xf60f054f869f150f,0x1f0209f06f8f40c6,0xf1e1f025d02e6fd,0x74f80f43f1b11b17,0x96f74f56f0339b3,0x19f604693440b9f0,0x7f22ff1f020614f2,0x90fb2f53f64ff5f1,0x3f69af02f663f22f,0x6b6b46f6026d27f7,0x8fcbfad7cf027f0,0xf930df00791f032f,0x69bf6f9f24fabf29,0xf50006f283f930df,0x393f26d6f07f0039,0x84f12f47f357f0bf,0xfac5200f3b3bac99,0x39b00f00fac1af00,0x7f33a6f84f79f1af,0xb99f13365f0afbd4,0xf2b091f394f92af9,0x30b44002b0e02b94,0xaf1b0e9a0b66f91e,0x4da9f1989ab1e898,0x6f993af4d6bf19ab,0x6a5f22a362bf06b1,0x5f3f5507c6b5f22c,0xf6005f60e50064af,0xc0068f2c51f2e07a,0x13a02a30426f1b67,0x7f11b3f061060200,0x220dbf97f4bf97f9,0x8f097f00b6fbf0df,0xb8f2e06afe7f97fa,0xf0e2660e204f2200,0x6f17f672f6d7f2a3,0xf0df81f10200c8fe,0xf66bcbf249f221b,0xd1e06000e26b200f,0xf03fe2f161f1214,0xd5f26f2f22f728fa,0x3dc6f11b0f13c102,0x44f3c00230f2dbf1,0xa7fc4f660660e1b6,0x21b205af0082f06,0xb1b11f61e06bf4f2,0x6afb7fc4f61b061,0xf2cf342f0082f61e,0x25f1cf221e0b4b25,0x3320b330b4b0b95f,0xcf4e30b0b330b232,0xb7bf0b45f0b35f35,0x520b4b0e0b4bebf9,0xb1e954f0b4b0b50b,0xe0b330e0b4b4b0b0,0xb0d8af0b0b99aa0,0xb0b330b3d8f0b332,0x9f986f0e90b0ba30,0x419c933a42f92cf8,0x1429af71f]) QC Tt Tu rfl (by decide+kernel)
def So:L LN:=(Sv++Sw)
theorem YV:LevelN true Qp 5 So:=(LevelN_append Un Uo)
def Zg:=toC16 So
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Y1:418=So.length:=by decide+kernel
def Sp:=[Dj::Kh,EX::Lx,EZ::JS,0x505000005050::J5,Az::O1,Az::AD::Is,Az::MO,Az::Lx,[Az,A,E,C,AQ,F],Az::Iz,Az::Kh,Am::R::K4,Am::JS,Am::Ns,Am::J5,Am::A::E::KW,A7::JR,A7::Io,AD::Bt::Io,AD::Lx,AD::JS,AD::JR,AD::Jr,AD::Ko,AD::Oh,A2::Is,A2::Io,[A2,A,E,C,Ao],A2::Ko,Ck::Io,C2::JS,Cm::Iv,O::JS,O::Ns,[O,A,E,C,AQ,D],O::J5,O::Pb,E5::IS,Ag::JS,O6,Ai::A::OF,Au::Lx,Au::JS,Au::NS,Au::Iv,GB::JR,E9::JR,GC::Lx,Bt::Lx,Bt::Kh,Dq::Lx,0xc0c00000c0c0000::Lx,R::Ab::K4,R::Ak::Iv,R::An::Iv,R::Jd,R::AM::Iv,R::BX::Iv,R::BL::Iv,[R,A,U,F,D],R::NS,R::A::Ly,R::A::IQ,R::A::KG,R::L6,NR,OU,CD::Iv,Ab::JS,DO::Ix,Ak::JS,Ak::JR,Ak::KO,Ak::Ko,Fe::Io,Fu::JS,GZ::JS,G1::JS,X::Bf::Iv,X::An::Iv,MQ,X::AM::Iv,X::A::Hk::Ir,X::A::0xbb00bb00bb00bb00::Ir,X::A::Hl::Ir,X::Pc,X::A::AX::Ir,X::Jb,X::NS,X::A::Ly,[X,A,C,F,0xff44ff44ff44ff44,D],X::A::NN,X::A::Kf,X::Ne,X::A::IQ,X::A::KG,X::A::Pd,X::L6,0x4444cccc4444cccc::Iv,0x44cc44cc44cc44cc::Iv,0x4c4c4c4c4c4c4c4c::Iv,Bf::Ns,Bf::OX,Bf::J5,Bf::Pb,0x5050f0f05050f0f0::IS,An::Eu::Ix,[An,A,E,C,CV,D],An::JR,[An,A,E,C,As,D],An::Ko,An::Oh,An::Nf,An::A::OF,An::E::Jm,Fw::Ix,CG::Io,AM::JR,AM::Jr,AM::Ko,AV::Io,AV::Kh,0x5f005f005f005f00::Ix,0x5f5f00005f5f0000::Is,Cq::Iv,Hc::It,Bl::Kh,A::OV,A::A5::It,A::BY::It,A::FB::It,L7,A::Ex::It,A::O5,I9,A::0xcc44cc44cc44cc44::Ir,A::Cr::Ir,A::Dw::Ir,A::E::NO,L4,[A,E,C,HS,D],[A,E,C,CV,F,D],A::E::C::LD,A::E::C::HT::KW,[A,E,C,FQ,F,D],[A,E,C,0xfaf0faf0faf0faf0,F,D],A::E::C::Dz::KW,OY,A::E::C::NT,[A,E,C,As,AQ,F,D],[A,E,C,As,F,D,Aq],A::E::C::LL,[A,E,C,As,F,D,Bs],A::E::O9,A::E::C::NP,[A,E,C,AQ,Ao,D],[A,E,C,H1,D],La,A::E::C::LI,[A,E,C,F,CW],[A,E,C,F,Ch],[A,E,C,F,Dg,D],[A,E,C,F,Ao,D,Aq],MR,Og,OZ,[A,E,C,F,D,AP],O0,[A,E,C,F,D,Dh],[A,E,C,F,D,Ii],[A,E,C,F,D,Aq,N],[A,E,C,F,D,Aq,Bs],[A,E,C,F,D,Aq,0xffffffaaffffffaa],[A,E,C,F,D,N,Bs],A::E::KQ,KF,[A,E,C,F,Ii],A::E::Pa,[A,E,C,0xff00ffaaff00ffaa,D],[A,E,C,0xff0aff0aff0aff0a,D],[A,E,C,0xffa0ffa0ffa0ffa0,D],[A,E,C,Ch,Ao],[A,E,C,Ch,Ao,D],[A,E,C,CB,D],[A,E,C,Ao,D,Aq],A::E::C::NQ,Lv,A::E::NT,A::E::LL,A::E::Km,[A,E,F,S,D,N],Jb,FB::It]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YW:LevelN true Qp 6 Sp:=levelStep_fast (nl:=418) (nx:=Zg) (decHints Q2 5210 [0x1df60cb1dfe91df3,0x3a1cbcf0fad1db3b,0xa0e0a283a3ba9bfa,0x3aa0e3a0e39f0df2,0x80ea993cb93cc90e,0xba25523aa21df38,0x1dfdc981ea9aec8a,0x4db4b1dfd91df88d,0x4e7fd7f341dd11b,0x760e07b6c1d812d6,0xb7b70f60f97b7b97,0xf0e7b77667b66007,0xa4f6fba4f667b6a4,0x1cd20934168f162c,0xb0e33ba3c710f9c8,0xb243b0af48864fa3,0x3beb3b94f23b0e03,0x83b3b82b0e3b883b,0x8877fb4c6c8c2b2b,0xb1b0a1dfb91df81b,0x1b781b8860e01b71,0xc61e74c80e61b677,0xcbd16b1012093673,0x4cb1dfc91df37c72,0x68c0d1741db10c60,0x1e3cb4406e4344fc,0xa7f2e01e31e0330f,0xdf0b331e086cb7f8,0x21df1711dfa33051,0xf1e3cb32350e3136,0xbc7f4b3f4f30f311,0xd51df1206081e34,0xe0261dfbb0022001,0xe092fc7fbb060060,0x8d1df60e0a7f0bb0,0x7f14db10ca91df81,0x9b41b430e4111b4b,0x82f0e392f044f4f3,0x714891df3770030f,0x41a2f41fb2f05f9d,0x91dfa1bf0e39da14,0x9ddb41f200241149,0x21f18f55f9d35f9d,0x1f9d9d15f0e9d45f,0x12e6f108f28f25f3,0x3327b72050f21a9f,0x420204403b2f9f2a,0x99020251f40f0e02,0x75f2b021e0fb2b20,0x1df21a20b20e0200,0x21df31122e41df72,0x251f95f2250e232b,0x7b7b2c2fab38f65f,0x1df80e2ab85f2d2f,0x23a1df26a1df219d,0x81df08f72080f51f,0x62f4400407406467,0xb60080f62f85f62f,0x990675f062f007b7,0xaf10e0670e090f00,0xf220e021e01e212d,0xe02202007b6022c2,0x242402981df00772,0xb02d2f2200bb1df0,0xf60e02202002c66,0xe566f2f7b0e07009,0xe05b5f3e5e5f6e01,0x3512217e055e0ed7,0x50e060e100400453,0x67bb0f60600561f5,0xe0e5f64e01e50500,0xe01e57b72fd5f7b1,0xed2e05e2f3e503d2,0x22512daf17e055e0,0x65c5f550e061e05,0xe50500a0f7b71f7b,0xa81df10e03d64e01,0xe04404004533516b,0x55007c660548f550,0xdf1e5354b32e21e0,0x931df855241dfb31,0x3f5a58f2a52a4b22,0x2e24d1e265f554b1,0x26b1bf5f1b6e203f,0x43f1e21e70e253f2,0x1df9330e27221e72,0x821df1411dfa3315,0x1dfc31df3350e313,0x6f3933731df83334,0x83f20e363f559331,0x20010baf120573f3,0x1df61e0161df2002,0xf262002200660056,0xf23e0b81df060063,0xf22007a1df60bb1d,0xf1e2003c6206f273,0x1e060e0a3f202243,0xb1df691df81ad1df,0x293f1b4fa1df471,0x4791df31e4c81df,0x93f6083f364770e4,0x4fe400260e060036,0xe01e722e026f2e30,0x151b1a5951e01e31,0x1b594b1e255354b3,0xe0f81df00825254b,0xc91f61e05b8f3e5e,0x91df1e01e53e06f,0xafc8ffaffaf263e0,0xa1f5c81fb1f0c0ff,0x59a8f0faf00d8f1c,0x3a0e3a006060e059,0x3a8abf0dfa2002fd,0xd3f90e3a3a3a3a4e,0xa25520ba3e3e8f93,0x4ff1fa0e38ad31df,0x919fa59fa9a9a3a2,0xf69f0e311ff8fe3f,0xb33b0e36d1dffc1d,0x6f3b3b09ff3f0e33,0xf39fc3f9929f82f5,0x4ff1f0e336f05f46,0x34bfa49fa9a9afd2,0xdd1f914f93b33b8b,0x4b393e1f3b02f3b5,0x4fc1f30f334f6d3,0xc3f20db1df0951f9,0xf8dbeb1dfbd1df02,0x8b3a338b3aa2f736,0x8acbfa1af2a0e0a2,0xe3b6f933b92e3a33,0x3b2e043b448b33b3,0x3b0e383bdbf857f0,0x54f043b0443b4433,0x3b1df609b591df34,0x99f54fd6f171db17,0x2035023b2abf20e0,0x203a31e03a3822b,0x3babbfa3a2002b1e,0x3a33a0e32002cb3a,0x2e09838932b93a0e,0x1e0393932e039393,0x1e2b23e021e00e4,0xf83343c1f2e3021e,0xb0441e0cb483b847,0xa32004484048f6f2,0x200202d1ff51df3,0x2e02822b20240040,0x2020202b23e02b2b,0xf061dfbb3b2c6fbb,0xbccbb2b0e23b5dd3,0xf02b22b2026b1e02,0xf02b3b07f3b03b74,0xf3a3a2ba7f022f17,0x4f84eb0e8e1ff61d,0x8820024488101df8,0x9f2b2b83b882bd9f,0x12f2a32328832f8c,0xd0240040e023b3b3,0x3b2b20e0822b28,0xb3b366f8a383a02b,0x88ebf2af843b0e83,0x3b8827f280e08244,0xe32b0e82b2b0e80e,0x1e01e41e31e04341,0xe00e42b440441e2b,0x8b8b2e34338b0e31,0x43b474f00e43b443,0x815f5af81e048af0,0x2a32320204f191df,0x23b4af29820303f,0x3e04040cf2044c82,0x91df022e0200fbf8,0xf7af2b3a3a8802f2,0x2b2b0e83b83b2b07,0x4f6fb7f3cf1cf6af,0x33b3b0202b9f45af,0x454f8af43e3436d,0x3b5af3bc9f6af17f,0xe08483e4040437f,0xdfac9442e03af67f,0xc92e0503b14f9391,0xb7af3b08d2e0ac9a,0xb6f6e042f5e0d9f3,0x2b334fe8f491df3,0x33cb33833cb33830,0x1cf822f2b042f02b,0xf2cfe9f32f88c3cf,0x75f2b0fbf88bff0,0xa8f022b0501df22b,0x1e03e4376f1e30e4,0x3e41e762e01e41e3,0xe4344f1e31e00e47,0xe622e01e41e31e03,0x4b21a20b21e05e41,0x3824b2335211224b,0x1e024b232320e4b3,0x4cf3e31e01e42e02,0x3e41e33e41e71e43,0x552cb8181b1a80ba,0x380e1bc1f5cf1e32,0xb19b1bd1dfab8838,0xc71125f7c1f317d,0x6f87761b81b881b7,0x69226161b16644f,0xe061b06dcf0e1b4e,0xb1ba33a17711e060,0xdf0e1b41142002d,0x1bb9f630df1e1b63,0x350e38b8b38ba31b,0x90e3a3383e31df32,0xdf235525239af6cf,0x921df322941dfd21,0xe2aa7cf2282ab0e2,0xeb1b0ea2992296a0,0x8a8a25523ae21df3,0x31b9aa8a6aa511df,0xf30b1338b3a5b35b,0xf323530e10e3851d,0x14b4b0e13183f31d,0x5b23911df811df0e,0xf0b2d1fa61df1235,0x21132f21df312213,0x1df211aaf21182ab,0xf0b21b2ab2263fc1,0xb61df0b6cf121213,0x10bdc0b1b0b5de3f,0xa11df2b11df21aaf,0xd11df1b5e11b2ab2,0x71df183a5ba1bc7f,0x8031df31880be1f3,0xab1811df0e125523,0x21df1180e1121df,0x15b13a33fd30b338,0xf32350e30b0b30b3,0x290b25223983041d,0x329329315b1662a2,0x19f0b80b0e8290e2,0x80e0b315b18a8a66,0xf388b41df231df83,0xf285741df582011d,0xf30b0e3ab8aa211d,0x14b20e344f3acc1d,0xb320e324b31131df,0x30b0e34b2332383a,0x1b10e376f3aec1df,0x3841df51e31b1b31,0xfa3a1e383834cf23,0xb4b0b7cf0e324ff1,0x310e0bec0b511df0,0xdf20b99aa0b0b5b1,0x7f0b8278f50b5c21,0x6d1dffc1df0b138f,0xe15b8b8ba1e30b8b,0x2f4fa41df1e13130,0x1df22835f8cf8255,0x2a5d1df20b204f0d,0x1b211b18331df24d,0xc41df2a31df31b82,0x8431df73f2226f23,0x252a90b1e28250e2,0x3535b1310b590b0e,0x994b125a5f58554b,0xf22e14b15b532955,0x3534b554bab121aa,0x1df855c2f51b114b,0x4b9335b5f61f5583,0x11df5955a997d1df,0xf0e2323f11df151c,0x8f58d2f5334bd41d,0x8a58f0b59f0b8854,0xb35b1311e0b0e8a,0x5238f331dfd01df3,0xb02f1d1df18aa52,0x1df8182e15ba3a0b,0x152521b38cf31b44,0x6df8f2d1df9af331,0xdfa41df0ba0ba34f,0x1dfd11df641df911,0xcf1521df1021df44,0x21df421df221df18,0xf0e838383fd41df3,0x1df631df285f431d,0xb2233b8fc8f52553,0x1ab56595565a5994,0x52824b3534b5ab15,0x93d1df0b9151220e,0x10b90b995590b14f,0x21df2e1aaf114b2e,0x4b641df1b4b554b1,0xe2fc5f5541df1b1b,0x6a6a866fa88a3e15,0xe1765e71e6be11e7,0x1e2be16e212f1e23,0x31e03e43e11e21e6,0x206b2e05e4be11e,0x11b51dfbb0022001,0xe106b1060361df0,0x40351df0bb000e10,0x71dfe61df874caf,0x1df1811df4551df7,0xb474b1dff71df845,0xe49b41b4751df74d,0x31b471e40081df30,0x1df351df03911df3,0x1df003311451df75,0x134e1be41e144065,0x20e021e01e31e07e,0x20010baf16202002,0x1df61e0251df2002,0x51dfa11df2660066,0xe02020e06002020c,0x6b861dfb11df2260,0x3e64e26b0e26b101,0x2d1f2040044db1df,0xc51df861df10200,0x100e1e0f0e1baf20,0xe0f2e0f74f0ee0f0,0x61df1125d09fe0f2,0x1e2618f9cf692f9,0xaaf211221162621e,0xe020020061610101,0x602440e0ed600662,0x6b1012c11df0e2,0x6616060606002002,0xf530df6162e16202,0x761df2530df21b07,0x21e600111b09cf06,0xfd81dfe81df62626,0x51df961dfd11dfd4,0x51df19cf16761df3,0x2d4f22f17f0ed4fa,0x3e2000e60602d4f,0xe01e27e01e20e11e,0x27f1e2be19e23e1b,0x10015335001e72e2,0x6bea1df71404116b,0xdf6b3e05f11df557,0xb00c61df1e0bdd61,0x71df47db44eb1df6,0x745f7271dfe1f814,0x88681df76747470c,0x451df271df8021df,0x2fc9f0e8116171df,0x92261681f677663,0x2e1daf002061a1df,0x611471df121dfdcf,0x6171dfd9fdcf1161,0x771a33adbacfa0f6,0x120033f022951df1,0x4f221dfe4fe4f144,0xdfd6fa71df321dfe,0xf0db71dfa51df971,0xdf147067437f0ee4,0xacfd71dfe71df421,0x3e1d8f771df8bfad,0x5e134e11e01e41e0,0x41e31e11e41e33e4,0x3e47e134e11e01e,0xe03e438b3e31e41e,0xbb51df2e03e41e31,0x3e4e61df3bf71df3,0x154e11e00e4081df,0x41df3be01e57e0be,0xf521dfcaf746047f,0xf1381df481df581d,0x1df33445c281dfe9,0x1dfd51df1e044362,0x1df3611df2e32d8d,0x41dddb11e0411471,0xdf2721df1e20e434,0x2daf2a9f9d1dfe41,0xa1df4233267b660e,0x16220e1daf246bf6,0x1df22f9f2100f2f0,0xf3344626781df298,0x1dfbaf1e0443821d,0x1df3311df2e3cdad,0x711baf0e01411441,0xf440344720ffa1df,0x2e50e0b81df4c81d,0x453351e7066e051b,0xe021121160e01400,0x1df00f3b4e38b372,0x3b061dff51df3b39,0x2fe3f61df3b291df,0xf191df0e3491df0,0xdf81b887700f40f0,0xa33a77661b61bbd1,0xf84114200211bdb1,0xbafd0b304fe17747,0xb3930ba0ba9a9a38,0x50f91b1b3591df34,0xf2e01e4411df2e39,0x42b9c691df2b161d,0xdf4402e41e31e03e,0xe002fe11e00e4791,0x4711df2e39e01e57,0xa91df8261df2e01e,0x5e41e31e03e481d,0xa4d1df0ba02fe11e,0xab8a0ba9a9a0b64f,0xf88d7fc91df8ab99,0x7f0e1860fab9b91d,0x7f3a0af0e87f7e18,0xb1df11364f7bfa38,0xdf4dddb42002e7fc,0xf12b21df2270f0a1,0x323200206b16a1d,0xfe14004044006002,0x205e2057f0e2002,0xdf2f21df3e260602,0x2002022001010db1,0x404112061e020323,0xf8031df882076671,0xcaf1db1551dfeb1d,0x1df84f0e861a1df,0xf02267766773a3a1,0x9f296f3144120098,0x1e43131df332002,0x89f2e34344662020,0xe10044141403344f,0x5e120e1027667020,0x1312f6b232320200,0x6f37667044006001,0xf0ddfb1df4139f88,0x1e431b3372a1dfa6,0x76f1b2e344770600,0x72062e0447414143,0x2af2e89e180e1711,0x366f79fa383a8ebf,0x744720021e71e611,0x42c1dff5f304f267,0x22b3fda1df20c1df,0xb43c1df02f828f70,0x71df1474db421f71,0x131f7446d38af9ba,0xfa71df04a1df71db,0x741f2a1df1b46f52,0xe1ecf0e105a1df,0xecf00471df10101,0x11214ff3f95ecf29,0x5fbcf62e04c1df00,0xc1df8431df880065,0x1b1b607ca1df00,0xe0404748877fbf08,0x121b221e060e0772,0x250e2001b602211b,0x8c1df2000e253f2,0xe124e1e5f63e025e,0x7e21e6ae294f1e2b,0x99f4a1df02531df,0xe201e60e27b1df22,0x602202207e203af2,0x31dfd0fd0f002260,0xdf651df1c1dfd0f6,0xf281df6aa1df68b1,0xed0f771dfbc9a1d,0xf2d0f66501df67f,0x3e33e01e6060662d,0x1e762e01e43731df,0xe473e41e31e03e4,0x66e05831df3e51e0,0x75e0571e57e01e7,0x72e21b221b22074e,0xd1b232324af271b7,0xf1b4da1df406f234,0x72712211b127ca1d,0xf7020266011b100,0xdf02a31df220202b,0xb1da1df12001b2c1,0x2323200cf0220206,0xa3f0e0200303f6b,0x200404220707020,0x206c1dfd61df1044,0xe100e150e106b01b,0xe0404003530e5003,0xdf6603c31df33114,0xdf1fa1df1610f1b1,0xf607e45e30344571,0xe1442e063e07a1d,0xdbf730df7e1730df,0xb4db41b3b1df3a3a,0x3f31df331102021,0x1071df4b1df361df,0x1441e34344caf1db,0x42e028a1df0e0414,0x5e45e3449e130e14,0x71cfb71df17115e0,0x1df41db191f61b47,0x421fda0df61b1bb7,0x1df2b0f068f91df6,0xf9a1df1b2cfacf38,0xcf52f52f131f06a1,0xacfcaf9cfbcf52f8,0x1b1b3a3a5af0e52f,0xdd03bf0202ba1df2,0x1e43341df3e341f,0xb1df181df561df2e,0xe0303e4671df01f2,0x1e07a1df07e41e31,0x1e31e03e4de134e1,0xc441df0c0c1e05e4,0xab1df751df3c1df0,0xdf1481df177761df,0x1df3cf6af0e0cd71,0xf66771b41b493f6c,0x54e141141b1faa1d,0xbe01e57e01e108e1,0xbe01e57e0be154e1,0x1e31e03e4be134e1,0x5541df3e51e05e4,0x1e54e06061b1b61e,0xd7e07c1df3e0523f,0xb606211b151b5503,0x2fcf60e5250061b1,0x67e09c1df6001e5,0x7e0be154e103d63e,0x61430df0e1be01e5,0x297af430df6160e1,0x1b0bcf01bab1df29,0xfeaf110201b71f1b,0x4c1dfeaf641dfea,0xbcf1171dfab1df06,0x942f0eaf00971df1,0xb1df0e06062e0292,0x41df3e34e05b1df6,0x3e41e762e01e438,0x11e00e473e41e31e,0xe71e685bf1e804fe,0xa41df9b765e71e61,0xc1df961df4c1df44,0x1df1581df1271df3,0x9b9b34f56f0e9be7,0x11717b2f7fb1df00,0xf1c1df80f0c1df7,0x1df02c41df2e244c,0x6b1b5c1df1b2208c,0x4e22bf2e20021e7,0xf0077022702a3f02,0xfc61df060d41dfc4,0xf60e0440c4f66c1d,0x400270e070e06090,0xf30b6d1dffc1df34,0xb0b5b0b0b0e3851d,0x1dfa61df0b3d1df4,0x371df0b1d1df0bb6,0x7d1df4b324f8bf1f,0x5cf32d1df34b16f3,0x8f4b0bbc1dfac1df,0xf0b0bf0bdc1df0b8,0xe03e54b95f4b0d1d,0x9e01e57e01e75]) QC YV Y1 rfl (by decide+kernel)
def Zh:=toC16 Sp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Y2:193=Sp.length:=by decide+kernel
def Sq:=[Az::Io,O1,AD::Io,Bp::Io,MO,Ag::Io,Bt::Io,Lx,Nt,Ak::Io,JS,Bf::Io,An::Io,Ns,OX,BC::Io,BX::Io,BL::Io,Kj,J1,JR,A::E::Ly,JK,Iz,J5,Kh,Lw,Ko]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YX:LevelN true Qp 7 Sq:=levelStep_fast (nl:=193) (nx:=Zh) (decHints Q2 1698 [0x102fb4f1e15b34e1,0x19bf01e140e16d0e,0xb4f4e1eb11c6f21e,0xfb4f8b4f73e168e1,0x78876b4f86872fb4,0x1f77ccfb76ec6c6,0x410e4e1f4147dc66,0x3e459f31e45b31e,0x4437c3e3cb4400e4,0x7ccfc73c2e00e44c,0x441e31e042c432e4,0xe219f2121e076e40,0x46f240223230e210,0x21d3e20e00e24022,0x67220cd0200d10f0,0x2209c0e207dc0e,0x2d6020020f005e2,0xe15b34e171e02267,0x1140e100e149f51,0x54e170e1f6f0e17d,0xe025257e01e107e1,0xb31e410e4f1f4149,0xf1e402e404f31e45,0xf3e399f71e437fb9,0xf7f6d7f2e01e4392,0xe41e31e0303e46ec,0xe0e7f00e40bf4403,0x1f11e04af29f0012,0x42e04050e030e0d,0x6e0505f52525522e,0x17de025257e01e76,0xb114bffd1e15b34e,0x114f21e1f9f01e18,0xe1fd4e170e174f0e,0xfd421f3fd347e143,0x1f404043fd31b300,0x39f3dd00d01b1b43,0x41f5b5b3345f25f,0x1f40f43f0f355f30,0x75f51f080f085f42,0xd2f438f72f60fc2f,0x2c490f70f4b2f040,0x20e01009c050f65f,0x200e42e030e02010,0x2b5f2323220020e0,0x21e041e622e04004,0x4432321e04b2f0,0x3f717022e0404044,0xcb77871e37710e7f,0x8383880e4271e027,0xa0f0641bc5f48e2f,0x5f38340e7ed77660,0x4404043737300646,0xf0e5b06700e74477,0x45f35f9f0dffcfd5,0xf13fc7ff5fe5f2bf,0xd133f158fad73fb0,0x148f71f1a3f53f13,0xf92f63f4d03f183f,0x43fe2f7c06f23fb5,0x31e48b4405f1d93f,0xe40e109f31e45b,0x3170e407f0e400e4,0x1411441133d310e,0xe488f198f178f010,0xb3f3e41e31e04432,0x40223230e24e00e4,0x260e20e1402269f2,0x1f1271f210e2170e,0x1011c0f05c011018,0x22051f0e2066166,0xd7f091f0204e202,0xf5c6022602260602,0x62b8f2c8f2e27dc0,0xd8f148f8d18d2162,0xd8d28d61a1f178f1,0x3cb1f628d26275f8,0x747873730e7eb776,0x12707072740e724f,0x1c3f1803f810e81e,0x17711661d3f6188f,0x61e71e6838f1e871,0x5b34e14e736f771e,0xbf01e141126f31e1,0xbf17f1e1e3f01e1a,0x141134e1f8f71e18,0xe05e41e31e03e4be,0xe168f21e15b34e11,0xe18d21140e179f0,0x3e103e124e170e16,0x2002085f0e200e16,0x34e102026062e02e,0xf76f1e116f81e15b,0xaf01e1a8f41e12a,0x84e1711da0df21e1,0xe68c2f1e81e179e1,0xd3e3765e71e61e71,0x2e03e41434f41434,0x5f4345b430e41e62,0x31e0304d2f434e4a,0x4470e460e402e41e,0x323f3e31e0205e40,0x762e03e4145bf414,0x495f4345b430e41e,0x41af04e41e31e05e,0x1e473e474461f01e,0xb33f8b18b38b11e0,0xf196f012e4114118,0x8b4c3f112f1d8f81,0x338b8b440f8b38b3,0x3345f18f8b8b5b8b,0x40e138b38b3008b,0xfc5f4c494f89f404,0x4f766f21bf1e0256,0x86f728fbd8c32f4,0xb86f0243f3e2010f,0x6f00e2126bf21201,0xf0e20701f1e7220b,0xf4f0e25b230e2050,0xf27bf2404e200232,0x7f00202208f2403a,0x2e00e2770a6f700e,0x1553f51525100227,0xc0f05c011011010,0x52e054e061e6f102,0xe046e0252532e050,0xd0e0b6f00e13e040,0x1f82f1e0a9f71e0c,0x4563f535355001,0xbf010e01091f2e04,0x2e041e0466c64f63,0xe044044353532e05,0xf1e00e400467f042,0xeb100b7f0e070020,0x112f1eb83feb1eb8,0xa1f6157fe6f6198f,0xebeb8eb2e7117116,0xb1b78876eb86860f,0xf7f64f638ebeb38e,0x41bed7fce9f22f76,0x67f2f1b4bc32f27f,0xe101b260c9f2676,0x4cb06fcb3cb3cbcb,0xf06b3f431f94f89f,0xfbe9f22f7b1f6084,0x11c32fd9f15d36f7,0xfcb3cb3cb4e8fc1f,0xcb38373006490f70,0x467f0433cbcb33cb,0xa6f3e74474400bf,0x260054fd6f2602d6,0x252550e4a2f15f00,0x10766766e0593f5,0x25251e054e06010e,0xe048e06032e06050,0xd57d1025e071e040,0xc0196f17da3f7d17,0x50d3f157f1c0f8d5,0xd57d5005080f7d7d,0xf47fa0f084f2e057,0x30fa7f0bb]) QC YW Y2 rfl (by decide+kernel)
def Zi:=toC16 Sq
theorem Y3:28=Sq.length:=rfl
def YS:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem YY:LevelN true Qp 8 YS:=levelStep_fast (nl:=28) (nx:=Zi) (decHints Q2 35 [0x2cec1d4c5bfb3e5b,0xfbd3c7cbc30f2d8c,0xe5b72f1e5bfc1c20,0xf11f9c01fcccd0d6,0xdcad82f10f6cf0]) QC YX Y3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACK:LowN true Qu Qp 9:=lowSearch Qw YY (by decide+kernel)
def Q3:Nat:=2428305790247048
def Ru:LN:=[0,1,2,3,4]
def Wm:L N3:=[(0,2,3),(1,1,3),(2,9,13),(3,3,11),(4,7,23)]
set_option maxHeartbeats 0 in
theorem S1:baseOK Q3 Ru Wm=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem Zo:SliceProp true Ru Q3 (12297829382473034410,5,[1,2,3,4],false):=mkSlice (w:=1) S1 Q7 TE (by decide+kernel)
def TS:L SliceD:=[(12297829382473034410,5,[1,2,3,4],false)]
theorem Vv:∀ s ∈ TS,SliceProp true Ru Q3 s:=fun s h=>by unfold TS at h;rcases List.mem_cons.mp h with rfl|h;exact Zo;cases h
def ACL:L (Nat×L N3):=[(0,[])]
def S2:Tabs:=(ACL.map (mkCut true TS),[],[[]],[3,7,13,15,19],[0,1,2,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem AAS:TabsP true Ru Q3 S2:=mkTabsP (cutsGood Vv (by decide+kernel)) (by decide+kernel)
def AAQ:LN:=[8,128,8192,32768,524288]
def AAR:LN:=[1,2,4,16,32,64,256,512,1024,2048,4096,16384,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zj:=toC16 S2.cuts
def Zk:=toC16 (S2.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Zl:DagCfg true Ru Q3 Wm S2 1 1 134217727 5 27 134217728 (ofL [18014398643699713,281474978807808]) (ofL [1152921504606846975,1152921504606846975,32767]) AAQ AAR Zj Zk:=mkDagCfg S1 AAS (by decide+kernel)
def ACN:L LN:=[[0]]
def Zm:=[Io]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Zn:LevelN true Q3 5 Zm:=levelStep_fast (nl:=0) (nx:=[]) (decHints ACN 2 [0x9e0]) Zl (LevelN_nil true Q3 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem ACM:LowN true Ru Q3 6:=lowSearch S1 Zn (by decide+kernel)
def Ql:Nat:=16188437396929961984
def Qm:LN:=[0,1,2,3,4,5]
def Up:L N3:=[(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,3,19),(5,1,33)]
set_option maxHeartbeats 0 in
theorem Qn:baseOK Ql Qm Up=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem VK:SliceProp true Qm Ql (18446744069414584320,9,[2,0,1,4,3],false):=mkSlice (w:=32) Qn Qt ACD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VL:SliceProp true Qm Ql (12297829382473034410,9,[2,5,4,1,3],false):=mkSlice (w:=1) Qn Qw ACK (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VM:SliceProp true Qm Ql (281470681808895,7,[3,2,0,5,1],false):=mkSlice (w:=0) Qn SU ACA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VN:SliceProp true Qm Ql (4294967295,7,[2,0,1,4,3],false):=mkSlice (w:=0) Qn QP ACF (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VO:SliceProp true Qm Ql (12297829379609722880,7,[1,3,4,2],true):=mkSlice (w:=33) Qn QM Tx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VP:SliceProp true Qm Ql (3689348814741910323,6,[0,2,3,5,4],false):=mkSlice (w:=0) Qn SY ACH (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VQ:SliceProp true Qm Ql (1085102592571150095,6,[0,5,1,4,3],false):=mkSlice (w:=0) Qn S1 ACM (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VR:SliceProp true Qm Ql (281470681743360,6,[3,2,0,1],false):=mkSlice (w:=32) Qn QT TB (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VS:SliceProp true Qm Ql (18374966859414961920,5,[2,0,1,5,4],false):=mkSlice (w:=8) Qn SS ACx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem VT:SliceProp true Qm Ql (4294901760,5,[2,0,1,3],false):=mkSlice (w:=16) Qn Rb SO (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ut:SliceProp true Qm Ql (2459565876494606882,5,[2,3,5,4],false):=mkSlice (w:=1) Qn Rx T1 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uu:SliceProp true Qm Ql (9838263505978427528,5,[2,4,5,3],false):=mkSlice (w:=3) Qn SJ ACi (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uv:SliceProp true Qm Ql (47851476196393130,5,[4,1,5,2],false):=mkSlice (w:=1) Qn Rx T1 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uw:SliceProp true Qm Ql (14355442858917939,5,[0,2,4,5],false):=mkSlice (w:=0) Qn TX ADj (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Ux:SliceProp true Qm Ql (225176545447116,5,[2,3,0,5],false):=mkSlice (w:=2) Qn SL ACl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uy:SliceProp true Qm Ql (3689348813882916864,5,[0,2,3,4],false):=mkSlice (w:=32) Qn Rz T4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem Uz:SliceProp true Qm Ql (14757395255531667456,5,[2,0,4,3],false):=mkSlice (w:=34) Qn RM Wb (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UA:SliceProp true Qm Ql (71777214277877760,5,[0,4,1,2],false):=mkSlice (w:=32) Qn Rz T4 (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UB:SliceProp true Qm Ql (18446462598732840960,5,[2,0,1,3],false):=mkSlice (w:=48) Qn Rb SO (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UC:SliceProp true Qm Ql (723401728380766730,5,[5,1,4,3],false):=mkSlice (w:=1) Qn Q7 TE (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UD:SliceProp true Qm Ql (4042322160,4,[0,3,1,4],false):=mkSlice (w:=4) Qn Rm SD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UE:SliceProp true Qm Ql (4222189076152335,4,[0,1,5,4],false):=mkSlice (w:=0) Qn TZ ABz (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UF:SliceProp true Qm Ql (56294136361779,4,[0,3,5,2],false):=mkSlice (w:=0) Qn TZ ABz (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UG:SliceProp true Qm Ql (280375465148160,4,[2,0,5,1],false):=mkSlice (w:=8) Qn Tl VA (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UH:SliceProp true Qm Ql (1085102592318504960,4,[0,1,4,3],false):=mkSlice (w:=32) Qn SQ We (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UI:SliceProp true Qm Ql (17361641477096079360,4,[0,3,1,4],false):=mkSlice (w:=36) Qn Rm SD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UJ:SliceProp true Qm Ql (9570295239278626,4,[2,4,5],false):=mkSlice (w:=1) Qn QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UK:SliceProp true Qm Ql (150117696964744,4,[2,3,5],false):=mkSlice (w:=3) Qn QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UL:SliceProp true Qm Ql (2459565875921944576,4,[4,3,2],true):=mkSlice (w:=33) Qn QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UM:SliceProp true Qm Ql (9838263503687778304,4,[3,4,2],true):=mkSlice (w:=35) Qn QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UN:SliceProp true Qm Ql (47851476185251840,4,[2,1,4],true):=mkSlice (w:=33) Qn QA QD (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UO:SliceProp true Qm Ql (14355442855575552,4,[0,2,4],false):=mkSlice (w:=32) Qn TV ABf (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UP:SliceProp true Qm Ql (187647121162240,4,[1,2,3],true):=mkSlice (w:=33) Qn Rf Sr (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UQ:SliceProp true Qm Ql (225176545394688,4,[2,3,0],false):=mkSlice (w:=34) Qn QF QQ (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UR:SliceProp true Qm Ql (3435921408,3,[2,0,3],false):=mkSlice (w:=18) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem US:SliceProp true Qm Ql (2814792717434890,3,[1,5,4],false):=mkSlice (w:=1) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UT:SliceProp true Qm Ql (37529424241186,3,[3,5,2],false):=mkSlice (w:=1) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UU:SliceProp true Qm Ql (2290649224,3,[2,4,3],false):=mkSlice (w:=3) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UV:SliceProp true Qm Ql (723401728212336640,3,[3,4,1],true):=mkSlice (w:=33) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UW:SliceProp true Qm Ql (14757170078986272768,3,[2,0,3],false):=mkSlice (w:=50) Qn Qv Qx (by decide+kernel)
set_option maxHeartbeats 0 in
theorem UX:SliceProp true Qm Ql (280375465082880,3,[2,0,1],false):=mkSlice (w:=40) Qn Qv Qx (by decide+kernel)
def Tn:L SliceD:=[(18446744069414584320,9,[2,0,1,4,3],false),(12297829382473034410,9,[2,5,4,1,3],false),(281470681808895,7,[3,2,0,5,1],false),(4294967295,7,[2,0,1,4,3],false),(12297829379609722880,7,[1,3,4,2],true),(3689348814741910323,6,[0,2,3,5,4],false),(1085102592571150095,6,[0,5,1,4,3],false),(281470681743360,6,[3,2,0,1],false),(18374966859414961920,5,[2,0,1,5,4],false),(4294901760,5,[2,0,1,3],false),(2459565876494606882,5,[2,3,5,4],false),(9838263505978427528,5,[2,4,5,3],false),(47851476196393130,5,[4,1,5,2],false),(14355442858917939,5,[0,2,4,5],false),(225176545447116,5,[2,3,0,5],false),(3689348813882916864,5,[0,2,3,4],false),(14757395255531667456,5,[2,0,4,3],false),(71777214277877760,5,[0,4,1,2],false),(18446462598732840960,5,[2,0,1,3],false),(723401728380766730,5,[5,1,4,3],false),(4042322160,4,[0,3,1,4],false),(4222189076152335,4,[0,1,5,4],false),(56294136361779,4,[0,3,5,2],false),(280375465148160,4,[2,0,5,1],false),(1085102592318504960,4,[0,1,4,3],false),(17361641477096079360,4,[0,3,1,4],false),(9570295239278626,4,[2,4,5],false),(150117696964744,4,[2,3,5],false),(2459565875921944576,4,[4,3,2],true),(9838263503687778304,4,[3,4,2],true),(47851476185251840,4,[2,1,4],true),(14355442855575552,4,[0,2,4],false),(187647121162240,4,[1,2,3],true),(225176545394688,4,[2,3,0],false),(3435921408,3,[2,0,3],false),(2814792717434890,3,[1,5,4],false),(37529424241186,3,[3,5,2],false),(2290649224,3,[2,4,3],false),(723401728212336640,3,[3,4,1],true),(14757170078986272768,3,[2,0,3],false),(280375465082880,3,[2,0,1],false)]
set_option maxHeartbeats 0 in
theorem Uq:∀ s ∈ Tn,SliceProp true Qm Ql s:=fun s h=>by unfold Tn at h;rcases List.mem_cons.mp h with rfl|h;exact VK;rcases List.mem_cons.mp h with rfl|h;exact VL;rcases List.mem_cons.mp h with rfl|h;exact VM;rcases List.mem_cons.mp h with rfl|h;exact VN;rcases List.mem_cons.mp h with rfl|h;exact VO;rcases List.mem_cons.mp h with rfl|h;exact VP;rcases List.mem_cons.mp h with rfl|h;exact VQ;rcases List.mem_cons.mp h with rfl|h;exact VR;rcases List.mem_cons.mp h with rfl|h;exact VS;rcases List.mem_cons.mp h with rfl|h;exact VT;rcases List.mem_cons.mp h with rfl|h;exact Ut;rcases List.mem_cons.mp h with rfl|h;exact Uu;rcases List.mem_cons.mp h with rfl|h;exact Uv;rcases List.mem_cons.mp h with rfl|h;exact Uw;rcases List.mem_cons.mp h with rfl|h;exact Ux;rcases List.mem_cons.mp h with rfl|h;exact Uy;rcases List.mem_cons.mp h with rfl|h;exact Uz;rcases List.mem_cons.mp h with rfl|h;exact UA;rcases List.mem_cons.mp h with rfl|h;exact UB;rcases List.mem_cons.mp h with rfl|h;exact UC;rcases List.mem_cons.mp h with rfl|h;exact UD;rcases List.mem_cons.mp h with rfl|h;exact UE;rcases List.mem_cons.mp h with rfl|h;exact UF;rcases List.mem_cons.mp h with rfl|h;exact UG;rcases List.mem_cons.mp h with rfl|h;exact UH;rcases List.mem_cons.mp h with rfl|h;exact UI;rcases List.mem_cons.mp h with rfl|h;exact UJ;rcases List.mem_cons.mp h with rfl|h;exact UK;rcases List.mem_cons.mp h with rfl|h;exact UL;rcases List.mem_cons.mp h with rfl|h;exact UM;rcases List.mem_cons.mp h with rfl|h;exact UN;rcases List.mem_cons.mp h with rfl|h;exact UO;rcases List.mem_cons.mp h with rfl|h;exact UP;rcases List.mem_cons.mp h with rfl|h;exact UQ;rcases List.mem_cons.mp h with rfl|h;exact UR;rcases List.mem_cons.mp h with rfl|h;exact US;rcases List.mem_cons.mp h with rfl|h;exact UT;rcases List.mem_cons.mp h with rfl|h;exact UU;rcases List.mem_cons.mp h with rfl|h;exact UV;rcases List.mem_cons.mp h with rfl|h;exact UW;rcases List.mem_cons.mp h with rfl|h;exact UX;cases h
def ABZ:L (Nat×L N3):=[(9,[]),(6,[]),(5,[]),(13,[]),(14,[]),(7,[]),(15,[]),(8,[]),(20,[]),(17,[]),(10,[]),(21,[]),(12,[]),(11,[]),(3,[]),(16,[]),(23,[]),(19,[]),(34,[]),(31,[]),(22,[]),(26,[]),(33,[]),(27,[]),(0,[]),(28,[]),(24,[]),(30,[]),(1,[]),(4,[]),(29,[]),(35,[]),(40,[]),(18,[]),(6,[(2,1,3)]),(38,[]),(6,[(2,2,4)]),(19,[(2,0,2)]),(7,[(0,0,3)]),(32,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(3,[(0,2,4)]),(7,[(0,0,1)]),(37,[]),(3,[(0,2,4),(2,1,5)]),(25,[]),(36,[]),(3,[(2,2,4)]),(0,[(1,0,4)]),(26,[(3,0,2)]),(26,[(3,1,2)]),(19,[(2,1,3)]),(33,[(3,1,2)]),(3,[(2,0,4)]),(7,[(2,0,1)]),(0,[(2,0,4)]),(3,[(0,0,4)]),(27,[(3,0,2)]),(3,[(2,3,4)]),(3,[(0,0,2)]),(2,[(0,0,1),(0,0,4)]),(1,[(1,0,4)]),(0,[(2,0,4),(0,2,4)]),(1,[(1,0,2),(3,4,5)]),(1,[(1,4,2),(3,0,5)]),(3,[(0,2,4),(3,5,3)]),(3,[(2,0,4),(3,5,2)]),(0,[(1,3,4),(0,2,4)]),(1,[(1,0,2)]),(1,[(1,2,4)]),(1,[(3,0,1),(1,5,2)]),(7,[(0,0,1),(0,0,3)]),(39,[]),(3,[(2,2,4),(3,5,0)]),(1,[(1,3,0),(3,0,1),(2,5,4)]),(1,[(3,3,2),(1,5,4),(3,0,1)]),(1,[(1,3,0),(2,5,4)]),(1,[(2,0,4),(0,3,4)]),(1,[(1,0,2),(3,5,1)]),(1,[(3,0,1),(0,3,4)]),(1,[(2,1,2),(2,0,4),(0,3,4)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(1,[(3,0,1)]),(0,[(1,0,2),(0,2,4)]),(1,[(1,2,4),(2,1,2)]),(1,[(2,3,4),(3,0,1)]),(1,[(3,3,2),(1,5,4)]),(1,[(2,3,4),(1,5,0),(3,0,1)]),(0,[(0,2,4)]),(1,[(0,3,4)]),(1,[(3,0,3)]),(4,[(1,1,2)]),(0,[(1,2,0),(2,5,4)]),(0,[(2,0,3),(2,2,4)]),(0,[(2,0,4),(1,5,2)]),(1,[(1,0,2),(0,3,4)]),(1,[(3,0,1),(1,5,4)]),(1,[(3,0,1),(1,5,2),(3,4,6)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(2,2,4)]),(0,[(3,0,2)]),(1,[(2,0,4)]),(0,[(1,3,4),(2,2,4)]),(1,[(1,0,4),(1,5,2)]),(1,[(1,0,4),(3,0,1)]),(1,[(1,2,4),(1,0,2)]),(1,[(2,1,2),(0,3,4)]),(1,[(2,2,4),(3,0,1)]),(1,[(1,0,2),(3,4,2),(3,5,1)]),(0,[(2,0,3)]),(1,[(1,0,3)]),(0,[(2,0,3),(3,0,4)]),(1,[(0,3,4),(1,5,2)]),(1,[(1,2,4),(0,3,4)]),(1,[(1,4,2),(3,3,5)]),(1,[(2,1,2),(1,0,4)]),(1,[(2,1,2),(2,0,4)]),(1,[(0,3,4),(3,0,1),(1,6,4)]),(1,[(3,0,1),(1,4,2),(3,0,6)]),(1,[(0,0,3)]),(1,[(0,0,4)]),(1,[(2,1,2)]),(1,[(2,3,4)]),(1,[(3,0,4)]),(0,[(1,0,3),(0,2,4)]),(0,[(2,2,4),(2,0,4)]),(1,[(1,0,2),(2,2,4)]),(1,[(2,1,2),(0,0,4)]),(1,[(2,3,4),(1,5,0)]),(1,[(3,0,1),(1,5,3)]),(1,[(3,0,3),(3,0,1)]),(1,[(3,0,4),(3,0,1)]),(1,[(0,3,4),(3,0,1),(1,6,2)]),(1,[(0,3,4),(3,0,1),(1,6,5)]),(1,[(1,2,4),(2,1,2),(0,3,4)]),(0,[(1,0,3),(2,2,4)]),(0,[(2,0,3),(3,0,2)]),(1,[(1,0,3),(3,0,1)]),(1,[(1,2,4),(3,0,1)]),(1,[(1,3,2),(3,0,5)]),(1,[(1,3,4),(3,0,1)]),(1,[(2,1,2),(0,0,3)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,2),(3,0,4)]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1),(3,3,4)]),(1,[(3,0,1),(3,5,3)]),(1,[(3,0,1),(3,5,4)]),(1,[(3,0,2),(1,5,4)]),(1,[(3,3,2),(1,5,0)]),(1,[(3,4,2),(1,5,0)]),(1,[(0,3,4),(1,0,2),(3,4,6)]),(1,[(0,3,4),(1,0,2),(3,5,6)]),(1,[(0,3,4),(1,0,2),(3,6,1)]),(1,[(3,0,1),(2,2,3),(0,3,4)]),(0,[(1,2,4)]),(0,[(1,3,4)]),(0,[(3,2,4)]),(1,[(1,2,3)]),(1,[(2,0,2)]),(1,[(2,0,3)]),(1,[(2,2,4)]),(1,[(3,3,4)]),(0,[(1,2,3),(2,0,4)]),(0,[(2,0,3),(1,0,4)]),(0,[(2,0,4),(3,5,2)]),(1,[(0,2,4),(3,0,1)]),(1,[(0,3,4),(3,5,1)]),(1,[(1,0,2),(2,3,4)]),(1,[(1,0,3),(0,3,4)]),(1,[(1,2,3),(2,0,4)]),(1,[(1,2,3),(3,0,1)]),(1,[(1,3,2),(3,4,5)]),(1,[(1,4,2),(0,3,5)]),(1,[(2,0,2),(1,5,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,1,2),(3,0,3)]),(1,[(2,2,3),(0,3,4)]),(1,[(3,0,1),(0,2,3)]),(1,[(3,0,2),(3,0,1)]),(0,[(0,2,4),(2,1,5),(2,0,4)]),(1,[(0,3,4),(3,3,2),(1,6,0)]),(1,[(0,3,4),(3,5,2),(3,0,1)]),(1,[(2,3,4),(3,0,1),(1,6,4)]),(1,[(3,0,1),(1,5,3),(2,6,4)]),(1,[(3,0,1),(3,4,2),(1,6,5)]),(1,[(3,0,2),(1,5,4),(3,0,1)]),(1,[(3,3,2),(1,5,4),(3,0,6)]),(0,[(1,0,3)]),(0,[(0,2,4),(2,1,5)]),(0,[(1,2,0),(0,5,4)]),(1,[(0,0,4),(3,5,1)]),(1,[(0,3,4),(1,5,0)]),(1,[(1,0,2),(3,0,1)]),(1,[(1,2,4),(2,3,4)]),(1,[(1,2,4),(3,0,2)]),(1,[(2,0,4),(3,5,1)]),(1,[(2,1,2),(2,2,4)]),(1,[(2,3,4),(2,0,4)]),(0,[(0,2,4),(1,0,3),(3,4,6)]),(0,[(0,2,4),(1,0,3),(3,5,6)]),(1,[(0,3,4),(3,2,1),(1,6,0)]),(1,[(0,3,4),(3,3,2),(1,6,4)]),(1,[(1,0,2),(3,0,1),(3,4,5)]),(1,[(1,2,4),(3,0,1),(0,3,4)]),(1,[(1,3,2),(3,0,1),(3,4,5)]),(1,[(1,4,2),(3,0,5),(3,2,1)]),(1,[(1,4,2),(3,2,1),(1,6,0)]),(1,[(2,3,0),(3,0,1),(1,6,2)]),(1,[(2,3,4),(3,0,1),(1,6,2)]),(1,[(3,0,1),(1,4,2),(3,3,6)]),(1,[(3,0,4),(3,0,1),(1,6,2)]),(1,[(3,3,2),(1,5,4),(0,0,6)]),(1,[(3,3,2),(3,0,1),(1,6,2)]),(0,[(2,2,3)]),(1,[(0,2,4)]),(1,[(1,3,4)]),(1,[(2,2,3)]),(1,[(3,0,2)]),(1,[(3,2,3)]),(1,[(3,2,4)]),(34,[(2,1,2)]),(0,[(0,2,4),(1,5,0)]),(0,[(1,0,3),(3,4,5)]),(0,[(1,2,3),(1,0,4)]),(1,[(0,3,4),(3,5,2)]),(1,[(1,2,3),(1,0,4)]),(1,[(1,2,4),(2,2,3)]),(1,[(2,0,2),(3,5,1)]),(1,[(2,0,4),(3,5,3)]),(1,[(3,2,1),(1,5,0)]),(1,[(3,2,3),(3,0,1)]),(1,[(3,3,0),(1,5,4)]),(1,[(3,3,4),(1,5,0)]),(0,[(0,2,4),(2,1,5),(1,0,3)]),(1,[(1,0,2),(1,4,2),(3,5,1)]),(1,[(1,0,2),(2,2,4),(3,0,1)]),(1,[(1,2,4),(2,1,2),(2,3,4)]),(1,[(1,3,0),(0,3,4),(2,5,4)]),(1,[(2,3,4),(1,0,2),(3,5,6)]),(1,[(2,3,4),(1,0,2),(3,6,1)]),(1,[(2,3,4),(2,0,2),(1,6,5)]),(1,[(2,3,4),(2,0,2),(3,6,1)]),(1,[(3,3,2),(1,5,0),(1,4,2)]),(1,[(3,3,2),(3,0,1),(1,6,5)]),(0,[(0,2,4),(3,5,0)]),(0,[(1,4,3),(0,2,5)]),(0,[(2,0,3),(0,2,4)]),(1,[(0,0,4),(1,5,2)]),(1,[(0,3,0),(3,5,1)]),(1,[(0,3,2),(1,5,0)]),(1,[(1,0,2),(0,4,5)]),(1,[(1,2,4),(1,0,4)]),(1,[(1,4,2),(0,0,5)]),(1,[(0,3,4),(1,5,2),(3,0,1)]),(1,[(0,3,4),(1,5,2),(3,6,1)]),(1,[(1,0,2),(0,4,5),(3,5,1)]),(1,[(1,0,2),(3,4,5),(3,5,1)]),(1,[(1,0,4),(3,0,1),(1,6,2)]),(1,[(1,3,0),(3,0,1),(0,5,4)]),(1,[(1,3,2),(3,0,1),(1,6,2)]),(1,[(1,4,2),(0,0,5),(3,2,1)]),(1,[(1,4,2),(0,3,5),(3,2,1)]),(1,[(2,0,4),(2,2,3),(0,3,4)]),(1,[(2,0,4),(3,5,3),(3,2,1)]),(1,[(3,0,1),(1,4,2),(0,3,6)]),(1,[(3,0,1),(1,5,2),(0,4,6)]),(1,[(3,0,1),(3,5,4),(3,6,2)]),(0,[(1,2,3)]),(0,[(3,3,4)]),(1,[(0,0,2)]),(1,[(0,2,3)]),(9,[(1,0,3)]),(0,[(0,0,4),(1,5,3)]),(0,[(0,2,4),(1,5,3)]),(0,[(2,2,4),(1,5,0)]),(0,[(3,2,0),(1,5,4)]),(1,[(0,4,2),(3,5,1)]),(1,[(1,0,2),(1,0,4)]),(1,[(1,0,2),(3,0,3)]),(1,[(1,0,2),(3,0,4)]),(1,[(1,0,4),(2,2,4)]),(1,[(1,2,4),(2,0,4)]),(1,[(1,3,0),(0,5,4)]),(1,[(2,0,4),(1,5,3)]),(1,[(2,0,4),(2,2,3)]),(1,[(2,0,4),(2,2,4)]),(1,[(2,4,2),(1,5,0)]),(1,[(3,0,1),(3,5,2)]),(1,[(3,0,2),(3,5,1)]),(1,[(3,2,4),(3,0,1)]),(1,[(3,3,0),(3,5,1)]),(1,[(3,3,2),(3,5,1)]),(1,[(3,4,2),(3,5,1)]),(0,[(1,2,0),(0,2,4),(2,5,4)]),(0,[(2,2,4),(1,0,3),(3,5,6)]),(0,[(2,2,4),(1,5,0),(2,0,3)]),(1,[(0,3,4),(1,5,0),(3,2,1)]),(1,[(0,3,4),(1,5,2),(3,2,1)]),(1,[(0,3,4),(3,5,1),(3,3,2)]),(1,[(1,0,2),(3,0,1),(1,6,2)]),(1,[(1,2,4),(1,0,2),(0,3,4)]),(1,[(1,2,4),(2,3,4),(3,0,1)]),(1,[(1,2,4),(3,0,1),(2,2,3)]),(1,[(1,2,4),(3,0,2),(3,0,1)]),(1,[(1,3,2),(3,0,5),(1,4,2)]),(1,[(1,4,2),(0,3,5),(0,0,5)]),(1,[(1,4,2),(0,3,5),(3,0,5)]),(1,[(1,4,2),(3,3,5),(0,0,5)]),(1,[(1,4,2),(3,3,5),(3,0,5)]),(1,[(1,4,2),(3,3,5),(3,2,1)]),(1,[(2,3,0),(1,0,2),(3,6,1)]),(1,[(2,3,4),(1,5,0),(2,0,2)]),(1,[(2,3,4),(1,5,0),(3,2,1)]),(1,[(3,0,1),(0,4,2),(1,5,6)]),(1,[(3,0,2),(3,0,1),(1,6,2)]),(1,[(3,0,4),(1,0,2),(3,6,1)]),(1,[(3,3,2),(3,5,4),(3,0,1)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,4),(1,0,2)]),(0,[(2,2,4),(3,5,0)]),(1,[(0,0,2),(1,5,4)]),(1,[(0,0,4),(3,5,2)]),(1,[(0,4,2),(1,0,5)]),(1,[(1,0,2),(0,3,5)]),(1,[(1,0,2),(2,1,2)]),(1,[(1,0,4),(1,0,3)]),(1,[(1,0,4),(1,3,5)]),(1,[(1,0,4),(2,2,3)]),(1,[(1,2,4),(1,2,3)]),(1,[(2,0,4),(1,5,2)]),(1,[(2,3,0),(1,5,2)]),(1,[(2,3,4),(1,5,2)]),(1,[(3,0,4),(1,5,2)]),(1,[(3,0,4),(3,0,2)]),(1,[(3,3,2),(3,5,4)]),(3,[(2,0,4),(2,3,4)]),(0,[(2,2,4),(2,0,3),(1,6,5)]),(0,[(2,2,4),(3,5,0),(1,0,3)]),(1,[(0,3,4),(2,0,4),(1,6,2)]),(1,[(1,0,2),(0,3,5),(3,5,1)]),(1,[(1,0,4),(1,0,2),(3,6,1)]),(1,[(1,2,4),(2,1,2),(2,0,4)]),(1,[(1,3,0),(2,5,4),(1,6,0)]),(1,[(1,3,2),(2,0,4),(3,4,5)]),(1,[(1,3,2),(3,0,5),(1,6,4)]),(1,[(1,3,2),(3,0,5),(3,0,1)]),(1,[(1,3,2),(3,4,5),(1,6,0)]),(1,[(2,0,4),(1,4,2),(3,3,6)]),(1,[(2,0,4),(3,5,1),(1,6,2)]),(1,[(2,1,2),(1,0,4),(2,2,4)]),(1,[(2,1,2),(2,0,4),(2,2,4)]),(1,[(2,1,2),(2,3,4),(2,0,4)]),(1,[(2,3,0),(3,2,1),(1,6,0)]),(1,[(2,3,4),(1,0,2),(3,4,6)]),(1,[(2,3,4),(3,2,1),(1,6,0)]),(1,[(3,0,1),(3,4,2),(1,6,0)]),(1,[(3,0,1),(3,5,4),(1,6,2)]),(1,[(3,0,2),(1,5,4),(0,3,6)]),(1,[(3,0,2),(3,5,1),(1,4,2)]),(1,[(3,0,4),(3,0,2),(3,0,1)]),(1,[(3,0,4),(3,2,1),(1,6,0)]),(1,[(3,3,2),(1,5,0),(2,0,4)]),(1,[(3,3,2),(1,5,0),(2,6,4)]),(1,[(3,3,2),(1,5,0),(3,0,1)]),(1,[(3,3,2),(1,5,0),(3,6,1)]),(1,[(3,3,2),(1,5,4),(2,0,4)]),(1,[(3,3,2),(1,5,4),(2,0,6)]),(1,[(3,3,2),(2,0,4),(1,6,5)]),(1,[(3,4,2),(1,5,0),(3,6,1)]),(20,[(1,1,3)]),(0,[(1,2,3),(3,0,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,4,3),(3,0,5)]),(0,[(1,4,3),(3,2,5)]),(0,[(2,4,3),(1,5,0)]),(0,[(3,2,4),(1,5,0)]),(1,[(0,0,2),(3,5,1)]),(1,[(0,3,2),(3,5,1)]),(1,[(1,0,4),(2,5,2)]),(1,[(1,0,4),(3,0,2)]),(1,[(1,0,4),(3,5,2)]),(1,[(2,0,2),(2,1,2)]),(1,[(3,2,4),(2,1,2)]),(7,[(0,3,0),(2,2,4)]),(1,[(0,3,2),(1,5,0),(3,0,1)]),(1,[(0,3,2),(3,0,1),(1,6,5)]),(1,[(0,3,4),(1,5,2),(3,3,2)]),(1,[(1,0,4),(1,4,2),(3,3,6)]),(1,[(1,0,4),(3,2,1),(1,6,0)]),(1,[(1,2,4),(2,1,2),(1,0,4)]),(1,[(2,0,4),(1,4,2),(3,0,6)]),(1,[(2,0,4),(3,4,2),(1,6,0)]),(1,[(2,0,4),(3,4,2),(3,6,1)]),(1,[(2,3,4),(1,5,0),(1,0,2)]),(1,[(3,0,1),(1,5,2),(0,3,6)]),(1,[(3,0,4),(1,0,2),(3,4,6)]),(1,[(3,0,4),(1,5,2),(3,2,1)]),(1,[(3,0,4),(3,0,2),(3,6,1)]),(1,[(3,3,2),(1,5,4),(1,0,4)]),(1,[(3,3,2),(1,5,4),(1,0,6)]),(1,[(3,3,2),(3,5,1),(1,4,2)]),(1,[(3,3,2),(3,5,1),(2,0,4)]),(20,[(0,1,2)]),(0,[(1,0,3),(0,0,2)]),(0,[(1,0,3),(0,0,4)]),(0,[(1,0,3),(2,0,4)]),(0,[(1,0,4),(0,0,4)]),(0,[(1,0,4),(2,0,2)]),(0,[(3,0,2),(2,0,2)]),(1,[(0,3,0),(1,5,2)]),(0,[(0,2,4),(2,0,4),(1,6,5)]),(0,[(0,2,4),(2,1,5),(2,0,3)]),(0,[(1,2,3),(2,0,4),(3,6,5)]),(0,[(2,0,4),(1,0,2),(0,2,4)]),(0,[(2,0,4),(3,5,2),(1,0,3)]),(1,[(0,0,4),(1,5,2),(3,2,1)]),(1,[(0,0,4),(1,5,2),(3,6,1)]),(1,[(0,3,0),(1,5,2),(3,2,1)]),(1,[(0,3,2),(1,5,0),(3,6,1)]),(1,[(1,0,2),(3,4,5),(3,2,1)]),(1,[(1,0,2),(3,4,5),(3,6,1)]),(1,[(1,0,4),(1,0,2),(3,4,6)]),(1,[(1,0,4),(1,4,2),(3,0,6)]),(1,[(1,0,4),(1,5,2),(3,3,6)]),(1,[(1,0,4),(3,0,2),(1,6,4)]),(1,[(1,0,4),(3,0,2),(3,6,1)]),(1,[(1,0,4),(3,4,2),(1,6,0)]),(1,[(1,0,4),(3,4,2),(3,6,1)]),(1,[(1,0,4),(3,5,2),(3,6,1)]),(1,[(1,2,4),(1,0,2),(2,3,4)]),(1,[(1,3,0),(1,0,4),(2,5,4)]),(1,[(2,0,2),(1,5,4),(3,2,1)]),(1,[(2,0,4),(1,5,2),(3,4,2)]),(1,[(2,0,4),(3,5,1),(3,4,2)]),(1,[(3,0,2),(1,4,2),(0,3,6)]),(1,[(3,0,4),(1,5,2),(3,0,2)]),(1,[(3,0,4),(3,0,2),(1,6,4)]),(1,[(3,3,2),(1,5,0),(1,0,4)]),(1,[(3,3,2),(3,5,1),(1,0,4)]),(0,[(1,0,2),(0,0,2)]),(0,[(1,0,4),(2,0,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,2,3),(0,0,5)]),(0,[(1,4,3),(0,0,5)]),(0,[(2,0,4),(3,0,4)]),(0,[(2,2,0),(1,5,3)]),(0,[(2,4,3),(3,5,0)]),(0,[(3,2,4),(3,5,0)]),(3,[(0,0,4),(3,5,3)]),(0,[(0,0,4),(1,0,4),(3,5,6)]),(0,[(0,2,0),(1,2,0),(3,5,6)]),(0,[(0,2,4),(1,4,3),(0,0,6)]),(0,[(0,2,4),(2,0,3),(1,6,5)]),(0,[(0,2,4),(2,0,4),(1,6,2)]),(0,[(1,2,0),(0,2,4),(1,6,3)]),(0,[(1,2,3),(2,0,4),(3,0,5)]),(0,[(2,2,4),(1,4,3),(0,0,6)]),(1,[(0,3,4),(1,5,0),(1,4,2)]),(1,[(0,3,4),(1,5,0),(1,6,2)]),(1,[(0,3,4),(1,5,0),(3,3,2)]),(1,[(0,3,4),(1,5,0),(3,6,1)]),(1,[(0,3,4),(1,5,2),(1,0,2)]),(1,[(0,3,4),(1,5,2),(1,0,6)]),(1,[(0,3,4),(3,3,2),(1,6,5)]),(1,[(0,3,4),(3,5,1),(1,0,2)]),(1,[(1,3,0),(0,3,4),(1,6,2)]),(1,[(1,3,0),(0,3,4),(3,6,1)]),(1,[(2,4,2),(1,5,0),(3,2,1)])]
def R6:Tabs:=(ABZ.map (mkCut true Tn),[],[[]],[13,19,29,30,33,35,41,45,46,47,51,53,55,62,63],[1,3,5,9,17,27,28,34,37,39,40,42,43,44,49,50,52,54,57,58])
set_option maxHeartbeats 0 in
theorem Zz:TabsP true Qm Ql R6:=mkTabsP (cutsGood Uq (by decide+kernel)) (by decide+kernel)
def Zx:LN:=[8192,524288,536870912,1073741824,8589934592,34359738368,2199023255552,35184372088832,70368744177664,140737488355328,2251799813685248,9007199254740992,36028797018963968,4611686018427387904,9223372036854775808]
def Zy:LN:=[2,8,32,512,131072,134217728,268435456,17179869184,137438953472,549755813888,1099511627776,4398046511104,8796093022208,17592186044416,562949953421312,1125899906842624,4503599627370496,18014398509481984,144115188075855872,288230376151711744]
def VC:=toC16 R6.cuts
def VD:=toC16 (R6.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem Qo:DagCfg true Qm Ql Up R6 473 473 1048575 15 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) Zx Zy VC VD:=mkDagCfg Qn Zz (by decide+kernel)
def Qr:L LN:=[[0,3,4,1,2,5,8,6,9,18,11,16,10,7,17,19],[12,13,15,22,23,21,25,27,26,20,32,31,34,38,35,37],[14,30,36,40,41,42,43,45,33,50,48,49,28,44,51,47],[53,24,55,39,56,52,64,65,58,54,59,71,61,79,62,63],[46,66,86,488,57,67,483,68,77,484,510,604,473,60,72,97],[119,485,489,493,496,511,715,1006,29,74,75,76,80,122,475,481],[486,498,500,584,78,87,92,136,480,490,492,495,497,515,518,531],[1002,1069,81,476,479,487,499,502,507,521,533,534,545,547,618,69],[70,82,83,84,85,88,89,491,494,504,506,517,543,91,95,96],[98,99,501,505,508,513,516,525,529,530,574,651,670,684,800,870],[73,100,101,102,105,106,107,108,109,110,111,112,115,116,118,239],[503,509,512,514,519,526,527,532,541,542,548,549,550,579,585,603],[612,615,631,693,700,765,767,783,796,799,804,90,94,117,120,121],[129,132,137,144,149,162,180,477,478,523,524,528,537,538,544,546],[551,562,580,582,587,590,598,613,616,617,638,640,642,665,725,786],[794,795,836,837,876,880,1127,103,123,124,125,126,127,130,131,133],[134,135,138,143,155,156,474,482,599,602,607]]
def RA:=[[DS,Da,C,F]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VE:LevelN true Ql 3 RA:=levelStep_fast (nl:=0) (nx:=[]) (decHints Qr 0 []) Qo (LevelN_nil true Ql 2) rfl rfl (by decide+kernel)
def VU:=toC16 RA
theorem VH:1=RA.length:=rfl
def RB:=[[Z,P,A,E,D3],Z::Pe,[Z,A,I,Aa,K],[Z,A,E,Aa,CB],[EY,J,Da,C,F],[AU,O,DR,E,C],[AU,O,J,E,EK],AU::DS::I1,AU::Ep::I1,[AU,J,0xcc0cee0ecc0cee0e,C,G],[A1,Ad,AS,C,W],Az::DS::I1,Az::Ep::I1,[Az,BM,E,Aa,F],[Az,Ew,E,Aa,F],[M,J,A3,C,K],[M,J,I,C,Cy],[0xffff000000f0,Ai,J,E,C],[0xffff0000f0f0,Ai,J,E,C],[Bp,Ds,A9,C,D],Ge::Bl::I1,[P,BW,BD,E,C],[P,A,Bi,U,Q],[O,J,E,EK,D],[O,J,E,Bj,W],Do::J6,Ai::0x22aa22aa22aa20a0::Jl,[R,A,A9,C,K],GF::OG,GK::Pe,[Ab,Fx,BM,E,F],[Ak,J,E,U,Q],[Ak,A4,A,E,U],[Bk,BC,BM,E,F],[H,AS,C,Af,W],J::BU::Kg,[J,Ac,C,F,DH],[J,Ac,C,F,CM],J::AL::JP,[J,Ae,AO,C,D],[J,Bx,Av,C,D],J::Bx::LE,J::A9::Kg,[J,E,EI,C,D],[J,E,C,0xff00ff0ff000f000,D],[J,E,C,D6,D],J::Da::JP,[J,Ap,C,0xff0fff0fff0f0000,D],J::AO::I7,[Ac,A4,AS,C,F],[Ac,BX,BM,I,C],[Ac,A,0xcc00eca0cc00eeaa,C,F],AL::A4::Nq,[Ae,BW,BD,C,F],Bx::Oi,[A4,A,Da,C,F],[A4,A,C,F,BG],[BV,BW,I,C,K],[BV,A,A9,C,K],[G6,BM,I,C,F],[BC,BM,E,AC,F],G7::BM::I1,G8::Ev::I1,BW::Hg::I1,BW::Ev::I1,[BW,BD,I,E,C],[BW,BD,Aw,C,F],Hb::BM::I1,[BD,A,A9,E,C],[A,I,C,CJ,Q],[A,I,C,EM,Q],[A,A9,E,C,CB],[A,Hw,Dy,C,F],[A,Aw,AG,0xfafaf0f0fafafafa,F],[A,AO,C,Af,W],[A,0xeeeecccceeeecccc,Aa,F,Q],[A9,E,AS,C,K],[AS,C,F,BG,Q]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem RH:LevelN true Ql 4 RB:=levelStep_fast (nl:=1) (nx:=VU) (decHints Qr 12 [0xf9b9b0e11f31f31f,0x911f11f931f31]) Qo VE VH rfl (by decide+kernel)
def RJ:=toC16 RB
theorem RI:78=RB.length:=rfl
def RP:=[0x22aa22aa::Ai::J6,[0xaa000000aa,A,I,E,C,AA],0x20a00000000::Pf,Ec::Pg,Ec::Mr,Ec::E::Ph,Z::Pf,[Z,Az,A,E,Aa,F],Z::Ef::Is,Z::P::BD::JY,Z::P::Ll,[Z,P,A,E,AB,K],[Z,P,A,E,Aa,K],Z::Pi,Z::Ad::Je,[Z,Ad,A,E,U,D],Z::Ag::KX,Z::Ag::Nu,[Z,Ag,A,E,U,S],[Z,Ag,A,E,AB,F],[Z,Ag,A,E,Aa,F],Z::Ai::J6,[Z,Ai,A,E,C,BH],Z::R::Ll,[Z,Ab,A,Ap,F,D],Z::A0::IS,Z::CE::Is,Z::Pj,Z::Oj,Z::L8,Z::J::I::Kg,Z::J::Bq::Ir,Z::J::JX,Z::J::E::J4,Z::Pg,Z::J::Lz,Z::GO::It,Z::Ax::A::KA,Z::CQ::Iv,Z::BV::Ll,[Z,BL,A,E,Aa,F],[Z,BD,A,I,E,C],[Z,A,I,U,Y,D],Z::A::I::KA,Z::A::Ah::Ke,[Z,A,E,AB,F,K],[Z,A,E,C,Cw,F],[Z,A,E,C,F,ES],[Z,A,E,Aa,F,K],[Z,I,E,AS,C,K],Z::E::Ph,EY::Pf,EY::Jn,[Dk,AU,O,J,E,C],Dk::AU::DR::I1,[Dk,AU,J,0xcccceeeecccccccc,C,F],Dk::Pi,[AU,M,O,J,E,C],[AU,O,Bb,E,C,G],[AU,O,J,Da,C,G],AU::Ai::L0,AU::H::Bb::I1,[AU,H,J,E,C,Ar],[AU,H,J,Da,C,F],AU::DR::I1,AU::Fm::KR,AU::J::AL::Ok,[AU,J,E,C,EK,F],AU::J::E::Pk,AU::J::KY,[AU,J,E,C,H2,G],AU::J::0xcccccececccccece::Ok,A1::Pi,[A1,O,J,E,C,W],A1::O::Aj::JY,A1::Ad::Je,[A1,Ad,A,I,C,W],A1::J::FF::MS,A1::A3::Iv,A1::A3::A::MS,A1::FF::Ph,[A1,AS,C,Y,F,W],F6::M::Bu::Nq,[Ed,Ab,Ak,A,E,F],[Ed,Ac,A,I,C,F],[Ed,A,E,C,AC,F],Ed::IG,0xa0a0aaaaaaaa::IG,[Az,Ad,H,A,E,Aa],[Az,A8,H,A,E,F],[Az,A8,H,A,E,Af],[Az,H,A,I,C,Af],[Az,H,A,E,Be,Af],[Az,H,A,E,Aa,Ar],Az::BU::Is,[Az,Bx,A,I,C,G],Az::C8::A::Ok,Az::Pl,Az::L9,[Az,A,E,Aa,F,AW],Az::Ni,Dl::M::Nu,DI::Jn,DI::Mr,DI::Ma,B9::M::Nu,Dm::Pi,[M,P,A,Aw,AG,C],[M,P,A,E,C,D3],[M,O,Ag,J,E,C],[M,O,Bb,J,E,C],[M,O,J,Aj,E,C],[M,O,J,Ah,C,D],[M,O,J,E,C,W],M::O::J::Kg,[M,O,J,Ap,C,D],[M,Ad,J,I,C,D],[M,Ad,A,I,C,W],M::Ag::A0::JY,M::Ai::J6,M::Ai::L0,M::Bt::OG,M::0xa0a0aaa0a0a0aaa::Nv,M::Co::Je,M::A0::Lb,M::CE::Ae::Nq,M::J::AF::Kg,M::J::A3::Ir,[M,J,Ae,I,C,K],M::J::Ae::Ke,[M,J,I,C,Y,K],M::A3::Ll,M::A3::A::MS,[M,Ae,A,C,Cw,F],M::Bu::NU,M::0xa0a0a000a0a0a000::Nv,M::BC::OG,[M,A,At,C,Cy,F],[M,A,BZ,Aw,C,F],[M,A,I,Aw,AG,C],[M,A,I,C,Aa,K],[M,A,I,C,BN,K],[M,A,I,C,BE,K],[M,A,I,C,Cy],[M,A,I,C,Cy,F],[M,A,Ah,Cs,C,D],[M,A,E,HI,C,F],[M,E,AS,C,AK,K],Ef::Nj,Gd::H::Je,[Gd,H,A,E,Be,D],[Bp,DM,A,E,C,N],Bp::BU::Ix,Bp::Ac::Oi,Bp::A4::Ix,Bp::A::A9::Jl,Ge::Jr,P::Do::Ix,[P,Ak,A,E,U,Q],[P,H,A,E,D3,D],[P,H,A,E,EL,D],[P,H,A,Bi,U,D],P::BW::Lb,P::Ew::Lb,[P,BD,A,E,C,AA],[P,A,E,C,AA,AI],[P,A,E,D3,N,G],P::A::Bi::JP,Bz::LM,[Bz,A,E,Aa,D,AW],0xcc0fcf00cc00c0::Io,Eg::Ol,O::Ei::J6,O::DL::J6,[O,R,A,I,AA,D],[O,Bb,J,E,D1,C],O::DR::J6,[O,J,Ac,Av,C,D],O::J::Ac::LE,O::J::AL::Jg,O::J::Ae::Jg,[O,J,Aj,B3,E,C],O::J::B3::Jl,O::J::B0::Jl,[O,J,E,Bv,C,D],[O,J,E,D1,C,D],[O,J,E,C,Ba,D],[O,J,E,C,AA,D],[O,J,E,C,BF,D],O::J::Nw,[O,J,E,C,D,Bw],[O,J,Ap,C,D,In],O::Ac::Oi,O::A4::Ix,O::GX::Ix,[O,A,I,E,Bj,D],[O,A,I,E,Bj,W],[O,A,B0,E,C,W],O::LF,[O,AS,C,BG,D,G],Do::IT,Do::IH,0xf033ff00f000f0::J7,C3::KZ,Gp::Bb::L0,Gp::KZ,CC::Ek::Je,CC::H::Je,Ad::H::J6,[Ad,H,G9,A,E,D],[Ad,H,BL,A,E,Aa],[Ad,H,A,I,Aa,D],[Ad,H,A,Cc,C,D],[Ad,H,A,Ap,Aa,D],Ad::J::A3::Jg,Ad::A3::Av::KE,Ad::A3::A::LE,[Ad,Aj,Av,A,C],[Ad,Av,AS,C,D],[Ad,DW,A,E,Aa,D],[Ad,A,I,C,D,Q],[Ad,A,E,AO,C,D],[Ad,A,E,U,D,Q],[Ad,A,E,Aa,D,Q],[Ad,A,AO,C,Y,D],[Ad,A,C,W,Im],Ad::AS::LE,[Ag,A0,A,E,N,G],Ag::L9,BS::A::EE::I1,BS::A::Nx,0xff00a000ff00a0::KZ,Ai::DM::Is,Ai::H::J6,Ai::Bb::L0,Ai::Dt::J6,Ai::J::AL::Jg,[Ai,J,Aj,E,C,G],Ai::J::Av::Jl,Ai::J::Bq::Jg,[Ai,J,E,C,EQ,D],[Ai,J,E,C,0xffff000000000000,G],Ai::KZ,[Ai,J,E,C,D,0xffffffff00ff00f0],[Ai,J,E,C,D,Im],[Ai,J,E,C,D,0xfffffffff0f0f0f0],[Ai,J,E,C,D,In],[Ai,J,E,C,D,0xfffffffffffff0f0],Ai::J::MT,Ai::Aj::Av::JY,[Ai,Av,E,AS,C,D],Ai::A::Nx,Ai::E::AS::LE,[DM,BX,A,E,C,N],DM::Bl::Is,CO::Lc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T6:LevelN true Ql 5 RP:=levelStep_fast (nl:=78) (nx:=RJ) (decHints Qr 176 [0x32f32f9a3f42f42f,0x1f7bcf72f862f11f,0x3f33fb5f6c5d23fa,0x2f32f31fd7f983f4,0xfd9fc9fd2f08fbc3,0xcfd9f91f5dbb5d93,0x93fd9fcbbb4dc9fc,0xf8b8b2d13fd2f97f,0xfebb0f9eb9eb8bb0,0x952f61f9e0f0aff9,0x8b5d4b9b9b10f11f,0xfeb9b5d80f4b09b,0xb702280f2971f9b8,0xb10f32f2931f31f8,0x1f9b0e98b98b8b98,0xf95d4b8d9b2299b7,0x1f11f31f03f81ff2,0x11f10fd4fd4f03f3,0xa5fd9f5d9b03f62c,0xf802dfb5f5d9b87f,0xabab62f913ffb8b7,0x2d4baa4b0eab8b4b,0x4baa4b1eaba2eaba,0xc4f05fe2f8db9b0f,0x2d81fc4fb3f33f]) Qo RH RI rfl (by decide+kernel)
def RQ:=[Gx::Jo,Gx::Io,0xa020a000a020a00::H::KS,0xa0a08000a0a0a0a::J7,Fa::A8::KS,Fa::Lc,Fa::MG,[Bt,H,A,I,Af,D],Bt::LF,0xa8a0aaa0a8a0aaa::H::KS,GE::L8,DN::Jn,DN::AF::IS,DN::Jj,DN::J7,R::BU::Iv,[R,Bc,A,C,K,G],R::A::I::Pm,R::Om,C4::I9,GF::On,GG::Nj,[GI,A,I,C,CJ,D],[Co,H,A,I,Y,D],GK::Pj,[Ab,Ak,BM,A,E,F],Ab::H::Cp::K4,[Ab,Fx,A,E,F,Q],[Ab,A,E,Bi,F,Q],[Ab,A,E,Dc,F,Q],Ab::A::Ap::LJ,A8::H::Ax::K4,A8::H::Ae::K4,[A8,H,Ae,A,Af,D],[A8,H,A,I,F,D],[A8,H,A,I,Af,D],[A8,H,A,E,Be,D],[A8,H,A,E,HK,D],[A8,H,A,E,H7,D],A8::DW::IS,A8::DW::KS,[Fd,H,A,E,CA,D],Fd::MU,[Fd,A,E,CA,D,Q],[Ak,H,J,E,U,D],Ak::J::KY,Ak::Pl,[Ak,A,I,E,U,Q],Bk::BJ::Is,[Bk,BC,A,E,F,Q],Bk::BM::Is,[Bk,A,E,U,F,Q],[Bk,A,E,F,FT,D],[Ay,H,J,E,F,D],[Ay,H,A,Cb,F,D],[Ay,H,A,Ah,F,D],[Ay,A,E,AO,F,D],H::GL::IS,[H,Bb,J,E,C,Ar],H::Bb::Pe,H::J::Ac::MS,H::Oj,[H,J,Ae,I,C,D],H::J::Ae::Ir,[H,J,Aj,E,C,Ar],H::J::Aj::Kg,H::J::I::I7,[H,J,E,C,AT,D],[H,J,E,C,FT,D],[H,J,E,C,Ar,W],H::J::E::I7,[H,Cp,A,U,F,D],H::C6::A::KA,[H,C6,A,Aa,Ar,D],H::Ac::Ph,[H,Ae,A,Be,F,D],[H,Ae,A,Be,Af,D],[H,Ae,A,AB,F,D],H::Ae::A::KA,H::Bx::Je,H::C8::Iv,H::0xa020a000a020a000::KS,[H,BC,A,I,Af,D],[H,G9,A,E,Ar,D],H::Ha::IS,H::Ha::KS,H::Hd::Je,[H,Hd,A,E,Be,D],[H,BL,A,E,Aa,Ar],[H,A,I,Be,Af,D],[H,A,I,C,CJ,D],[H,A,I,C,EM,D],[H,A,I,C,BN,D],[H,A,I,C,Af,W],[H,A,I,C,CA,D],[H,A,I,Aa,Ar,D],[H,A,I,Aa,D,K],H::A::Cb::L1,H::A::Cc::I7,[H,A,Cc,Aa,Ar,D],H::A::Ah::I7,[H,A,Ah,C,FX,D],H::A::Bd::I7,[H,A,E,Be,Af,AI],[H,A,E,Be,CA,D],[H,A,E,AB,Af,D],[H,A,E,EL,F,D],[H,A,E,Aa,Af,D],H::A::Ap::KA,H::A::Ct::KA,H::I::AS::I7,H::AS::Oo,B1::A::Hw::Ok,0xfc30ff00fc30ff0::IN,Fg::II,DP::MV,Eo::Lc,A0::Ae::A::Jg,A0::MU,DQ::KZ,Fj::II,BJ::Jn,BJ::IG,Fl::J::JQ,GN::Jn,GN::Io,Ds::Om,0x22a822a822a822a8::GW::Ip,[Bb,J,GP,E,C,G],Bb::J::GR::I1,Bb::J::KY,DS::Jn,DS::Io,Fm::Dt::It,Ep::Jn,Ep::Io,0x22aa222a22aa2222::Iw,Dt::Oj,J::GP::Iu,J::GR::It,J::AF::Ae::Jg,J::AF::IJ,J::AF::Kv,J::BU::It,J::A3::Jf,J::Ac::I::JP,J::Ac::KY,J::Ac::Ny,J::Ac::Lm,J::AL::Av::Ir,J::AL::U::Jg,[J,AL,C,AH,D,G],J::AL::I2,J::AL::I3,[J,Ae,Av,C,D],J::Bx::I::Jg,J::Bx::Iu,J::Du::Ip,[J,Aj,DU,E,C,G],J::Aj::DV::I1,J::Aj::KY,[J,Aj,E,C,AP,G],J::DU::Iu,J::A4::It,J::Bc::J3,[J,Av,Ap,C,D],J::CF::It,J::DV::It,J::I::E::Pm,[J,I,C,Cy,D,G],J::A9::It,J::B0::Kg,J::Ah::K5,J::E::AO::L1,[J,E,AO,C,D,K],J::Op,[J,E,D1,C,CB],J::NV,J::NW,J::OH,J::NX,[J,E,C,EK,F,D],[J,E,C,Bj,F,D],J::Nz,J::Kw,J::NA,J::JL,[J,E,C,FM,CB,G],[J,E,C,0xf2faf0f0f2faf2fa,F,D],[J,E,C,F,D,0xffff020affff0000],[J,E,C,F,D,DF],J::Iw,[J,E,C,F,D,0xffff20a0ffff22aa],[J,E,C,F,D,DH],[J,E,C,F,D,CM],[J,E,C,F,D,0xffffdf5fffff0000],J::J8,[J,E,C,F,Q,W],J::JM,J::Mb,[J,E,C,F,W,CM],[J,E,C,H2,D,G],J::NY,[J,E,C,FT,D],J::NZ,0x22aaa2aa22aaaaaa::Iw,AF::Av::A::I7,[AF,Av,A,AC,F,D],AF::A::B0::Kg,[AF,A,E,Bj,F,D],AF::LF,AF::A::Nk,BU::BV::Iv,BU::BX::Ix,BU::Jj,BU::J7,BU::IH,BU::Ma,[A3,A,C,BR,G],[Ax,A,C,AC,F,Q],Ax::A::Aa::LJ,[Ac,A4,A,I,C,F],Ac::Pl,Ac::BX::Oi,[Ac,BM,A,I,C,F],[Ac,A,I,U,C,Q],[Ac,A,I,A6,C,Q],[Ac,A,I,C,F,DF],[Ac,A,I,C,F,DH],[Ac,A,I,C,F,CM],[Ac,A,I,C,Ar,Q],Ac::A::Hs::JP,Ac::A::Cc::JP,Ac::A::Ah::JP,Ac::A::Bd::JP,[Ac,A,E,AB,F,Q],Ac::Ni,Ac::A::AO::MS,Ac::I::AS::JP,C7::A::Cc::Ir,AL::MW,Ae::BW::NU,Ae::BD::A::Pk,[Ae,A,I,AO,C,D],Ae::A::Lm,0x333f030f333f0000::Io,CQ::A::JZ,Eq::A::Ah::JP,Bx::Pn,Bx::Hh::Je,Bx::MX,Bx::II,Bx::I::AS::Jg,Du::Po,Du::A::I2,C8::BX::A::Jg]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T7:LevelN true Ql 5 RQ:=levelStep_fast (nl:=78) (nx:=RJ) (decHints Qr 139 [0x3f75f2c72f8b8d99,0x5fe4fe4f857f57fc,0x4ff4f985fe4f31f8,0x1ff0f0cc3f00f4f0,0xd3fae3fa5d5d77fa,0xfd3f24f15fe7fb7f,0x14f18fd3f2d31f32,0xf7e0fd2f9f2f5d5d,0xf0f80f9b95f61f42,0x87fabebf0fe3f67f,0xf9b5d95fabab1a5f,0x77f5d4bcbcb23f71,0x2fc3f5d9bebcbcba,0xc3f5b13f91f8e4f6,0xcbcbf0fa1ff0f67f,0x22fb8bfb95f4b97b,0xfd5f0e90ea4b99ab,0xe7fe9fc7fe9fa02d,0x24ff0f67f15f931f,0xfc5fa1f0a02df18f,0x87ffba5f77fa7fa7,0xb7f]) Qo RH RI rfl (by decide+kernel)
def RR:=[C8::Hh::Iv,Aj::DU::Av::JY,Aj::Pl,Aj::A::Hu::I1,Aj::L9,[Aj,A,E,AO,C,K],[Aj,A,E,C,Bj,F],[Aj,A,E,C,F,DF],[Aj,A,E,C,F,0xffffcf0f33ff0000],[Aj,A,E,C,F,DH],[Aj,A,E,C,F,CM],Er::II,A4::BX::Ix,A4::BL::Is,A4::A::EB::Jl,A4::Mc,A4::A::LO,A4::Io,A4::J7,A4::NB,A4::Jr,A4::Pp,A4::Ma,[Bc,BV,A,C,K,G],[Bc,BD,A,E,C,G],Bc::II,[Bc,A,E,C,F,DH],[Bc,E,AS,C,K,G],GX::Io,Av::AS::K0,Av::AS::I7,0x3c3c3c003c3c3c00::IW,Ft::II,CF::IG,0x3ff30ff03ff30ff0::IN,DV::J7,0x88008a0a88008800::Io,0x8800a8a08800aaaa::Io,0x8808aa0a8808aa0a::IP,0x88880a0a88880000::II,BV::A::I::Pm,BV::Om,G6::MW,0x8a0a88008a0a8a0a::Io,BC::LF,[BC,A,E,AC,F,Q],DW::Lc,DW::MG,G7::II,G8::J7,BW::Jj,BW::On,BW::LP,BW::J7,Hb::II,DX::Iw,0xaa00a0a0aa00aaaa::Jr,BX::A::A9::Jl,[BX,A,E,C,D6,D],0xaa00aa0aaa00a000::Io,BL::L9,[BL,A,E,Aa,F,AW],BL::Ni,[0xaaaa0000aaaaaaaa,A,Aw,AG,C,F],Hg::A::E::Pk,BM::A::EE::I1,[BM,A,E,C,AC,F],BM::IG,[Ev,A,E,C,Bj,F],Ev::A::E::Pk,Ew::Jj,Ew::IG,[BD,A,I,E,C,AA],BD::A::Aw::Pk,A::0xc000cf0fc000cc00::It,[A,Hn,E,Dy,C,F],[A,Bm,C,F,Q,Al],A::0xc3c3c300c3c3c300::Ip,A::I::A9::Kg,A::I::EE::JP,[A,I,E,EI,C,D],[A,I,E,C,Bj,K],[A,I,E,C,AA,AI],[A,I,E,C,D6,D],A::I::Db::I7,A::I::AO::I7,[A,I,U,Y,D,Q],[A,I,C,AC,F,Q],[A,I,C,AC,AI,G],[A,I,C,BN,N,G],[A,I,C,F,BG,Q],[A,I,C,CA,D,Q],[A,I,C,0xfff3ccf0fff3ccf0,D,G],A::I::Aa::LJ,[A,I,Aa,N,K,G],A::0xcc00cf0fcc00c000::It,A::A9::IM,[A,A9,E,C,F,CM],A::A9::Lz,A::A9::Kg,A::A9::IX,[A,B0,E,C,AK,K],[A,Ah,C,F,Q,CL],[A,Ah,C,F,Q,Al],[A,Ah,C,F,CL,Bw],[A,Ah,C,F,Al,Bw],[A,Ah,C,FX,N,G],A::Hx::KY,A::DZ::Nx,A::Bq::Nx,[A,Aw,HA,AG,C,F],[A,Aw,AG,C,HN,F],A::Aw::AG::Pk,[A,Aw,AG,AC,F,G],A::E::EF::JP,A::E::AO::I7,[A,E,Bi,U,F,Q],[A,E,U,Aa,D,Q],[A,E,A6,Aa,D,Q],[A,E,Be,CA,D,Q],[A,E,AB,F,BP,Q],[A,E,AB,F,B8,Q],[A,E,AB,F,Q,Al],[A,E,Dy,C,F,ES],[A,E,C,Bj,AE,BR],[A,E,C,CJ,F,Q],[A,E,C,EM,F,Q],[A,E,C,FP,F,Q],[A,E,C,0xf3ff030ff3ff0000,F,D],[A,E,C,AE,0xfc00ff0ffc00fc00,D],[A,E,C,F,CX,Q],[A,E,C,F,CX,Bw],[A,E,C,F,BG,Q],[A,E,C,F,BQ,Q],[A,E,C,Ar,FV,D],[A,E,Bj,AK,F,W],[A,E,Bj,F,S,W],A::E::0xf0fcf0fcf0fcf0f0::LJ,[A,E,Aa,F,BP,Q],[A,E,Aa,F,H6,D],[A,E,Aa,F,D,0xffff0f0ff0f00000],[A,E,Aa,F,D,0xffff0f0ff0fc0000],KT,[A,E,Aa,F,B8,Q],[A,E,Aa,F,Q,Al],A::E::0xf0fcf0fcf0fcfcfc::LJ,A::AO::Oo,I::E::AS::Pm,A9::Ma,[E,AS,C,Bj,F,D],[E,AS,C,Bj,F,W],[E,AS,C,AA,F,W],[E,AS,C,F,D,DF],[E,AS,C,F,Q,W],[E,AS,C,F,W,CM],AS::N0,AS::Nl,[AS,C,F,Id,D,G],AS::Nk,AS::AC::AK::IZ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T8:LevelN true Ql 5 RR:=levelStep_fast (nl:=78) (nx:=RJ) (decHints Qr 96 [0x9a02dfc5f985f1e9,0xabeb4b2d4b4babfb,0x7f43fe5f0babeb1e,0xd712df04f2df3f9c,0x12dfb12df2afe5f8,0xf3affb9c12df1af8,0xdff3f9812df4aff7,0x3f1af712df52fc12,0x923f08fb12df2afa,0x31f24fe3f033fb5f,0x3f9932f10fd5f18f,0x1f52e972f99d7f94,0x7f014f03f1e075f3,0x1eab2d08f8d915fe,0xb4bd3f4b4bababeb,14]) Qo RH RI rfl (by decide+kernel)
def RC:L LN:=(RP++(RQ++RR))
theorem QG:LevelN true Ql 5 RC:=(LevelN_append T6 (LevelN_append T7 T8))
def QK:=toC16 RC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem QI:672=RC.length:=by decide+kernel
def RS:=[0xfc000000fc::M::Ad::JY,F4::AU::J::KR,F4::KH,Ec::LQ,F5::Jo,F5::MH,Z::Gi::Io,Z::P::O::Ix,Z::P::Ms,Z::P::O6,Z::P::Mt,Z::P::Jh,Z::P::Mc,Z::P::J9,Z::P::La,Z::P::IH,Z::P::Lb,Z::P::IG,Z::E2::Io,Z::O::Ms,Z::O::Ab::IS,Z::O::IT,Z::O::IH,Z::Ad::Io,Z::Ad::Ix,Z::Ag::Ai::Is,Z::Ag::R::Is,Z::Ag::Ab::Is,Z::Ag::Oq,Z::Ag::KI,Z::Ag::A::Bq::I1,Z::Ag::MI,[Z,Ag,A,E,C,AH,F],Z::Ag::Of,Z::Ai::IT,Z::Ai::LH,Z::R::Mt,Z::R::Jh,Z::R::IH,Z::CD::Io,Z::Ab::AN::IS,Z::Ab::IH,Z::B1::Is,Z::DQ::Io,Z::Pq,Z::Jn,Z::J::IE,Z::AL::Jh,Z::Pr,Z::Bc::Io,Z::BK::Io,Z::A::At::Lz,Z::Or,Z::A::Hr::It,Z::A::I::Bq::Ir,Z::Ps,Z::A::I::E::J4,Z::LQ,Z::A::I::Lz,Z::Jj,Z::LR,Z::Pt,Z::A::DY::It,Z::A::FD::It,Z::Ln,Z::I9,Z::A::Ah::KG,Z::Os,[Z,A,Bq,E,AX,C,F],Z::Mu,Z::A::E::U::Ke,[Z,A,E,U,Y,F,D],Z::MJ,Z::J9,Z::A::E::AB::I8,Z::Md,Z::Me,Z::Jo,Z::Mf,[Z,A,E,C,F,CY,D],Z::Mg,Z::K6,[Z,A,E,C,F,DC,D],Z::Mh,[Z,A,E,C,F,BH,N],[Z,A,E,C,F,S,K],Z::IG,Z::JN,[Cj,P,A,E,C,AI],Cj::B2::Is,Cj::B2::KU,Cj::Nm,Cj::Pu,[Cj,A,E,C,F,S,AI],Dk::Pf,Dk::Jn,AU::M::KX,AU::O::KZ,AU::O::L0,AU::H::KX,AU::H::Jn,AU::Bb::KR,AU::J::IR,AU::J::Da::Ok,A1::O::IT,[A1,O,A,I,E,C,W],A1::O::J7,A1::Jn,A1::Pg,A1::AF::Io,A1::AF::J7,A1::Mr,A1::Jj,A1::A::I::FF::MS,A1::LR,[A1,A,I,C,Y,F,W],A1::A::B0::IM,[A1,A,E,C,AK,F,W],[A1,A,E,C,F,S,W],F6::NC,Dl::M::O::Is,[Dl,M,O,A,Ap,C,F],Dl::Jq,DI::Jp,DI::Jt,Am::M::Jn,Am::M::IG,Am::Bz::Ot,Am::Ad::Ot,Am::Mi,Am::LS,Am::MY,DJ::M::P::Is,DJ::Mi,[DJ,A,E,C,F,BP,G],B9::M::O::Is,B9::M::MI,B9::A::Bm::Ip,B9::Jq,Dm::O::IT,Dm::Ln,Dm::I9,Dm::JN,M::P::Ay::Lb,[M,P,Ae,A,C,K],M::P::Ll,[M,P,A,Aw,C,K],[M,P,A,E,AB,C,K],[M,P,A,E,AG,C,D],[M,P,A,E,AG,C,K],[M,P,A,E,C,Aa,K],[M,P,A,E,C,AI],M::CN::Io,M::O::Ag::Ab::JY,[M,O,Ag,A,I,E,C],M::O::R::Je,M::O::Ab::Lb,M::O::J::I::Jl,M::O::Jn,M::Pi,[M,O,Aj,A,I,E,C],M::O::A::Bm::Jl,[M,O,A,I,Ah,C,D],[M,O,A,I,E,C,W],M::O::Jj,M::O::ND,M::O::Pv,M::O::A::Bd::Jl,[M,O,A,E,Cs,C,D],M::O::Jo,[M,O,A,E,C,Df,D],M::O::LP,[M,O,A,E,C,F,DG],M::O::J7,M::Ad::Je,M::Ad::Mc,M::Ad::Lb,M::Ag::KX,M::Ag::AF::Is,M::Ag::Nu,[M,Ag,A,E,U,C,S],[M,Ag,A,E,AB,C,F],[M,Ag,A,E,C,Aa,F],[M,Ag,A,E,C,AK,F],M::Gs::Is,M::BB::Mc,M::Ai::IT,M::Gu::Jn,M::R::AN::NU,M::R::Ae::NU,M::R::Ll,M::Co::Io,M::Ab::Ae::Iv,M::Ab::Ae::NU,M::Ab::JN,M::Ay::Ae::Is,M::Ay::Jj,[M,Ay,A,E,AG,C,F],M::A0::Io,M::A0::Ix,M::A0::IS,M::CE::Is,M::CE::IH,M::GM::Jn,M::Pj,M::J::AF::It,M::L8,M::J::I::Kg,M::J::I::IX,M::J::JX,M::J::Kk,M::J::N1,M::J::IE,M::J::I6,M::Pg,M::J::Lz,M::GQ::It,M::AF::Mr,M::AF::Jj,M::AF::J7,M::AF::IH,M::A3::Jh,M::Ax::A::C::KA,M::Ae::A::At::Ke,M::Ae::A::BZ::Ke,M::Ae::A::I::Ke,M::Ae::Ll,M::Ae::Nv,M::Ae::Pc,M::Ae::A::U::Ke,[M,Ae,A,C,BE,F,K],[M,Ae,A,C,Af,K],M::CQ::Iv,M::GU::Io,[M,Aj,A,E,C,AK,F],M::Bc::Io,M::Bu::Iv,M::BK::A::IX,M::Fq::Io,M::CR::Is,M::CR::Io,M::CR::IH,M::DX::It,[M,A,At,C,Y,F,K],M::A::BZ::Lz,M::A::CI::Lz,M::A::FC::I1,[M,A,I,Aw,C,K],[M,A,I,E,Cs,C,D],[M,A,I,E,Dx,C,D],[M,A,I,E,AG,C,D],[M,A,I,E,AG,C,K],[M,A,I,E,C,AK,K],[M,A,I,E,C,S,K],M::Nm,[M,A,I,U,C,Y,D]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem T9:LevelN true Ql 6 RS:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1569 [0xb90b29b0b227b7b,0xaf2af20b2298b8b9,0x46bbb32f5b15f1b3,0x9f934df7cc12a3df,0x682e6cb69c9f83fd,0x554df99cb98898b8,0x980e989cb888b899,0xf6672df91c5382df,0xf0f0fa1f089f2f81,0x6fbe0f696fbb0fb5,0x2df0e9b0f33fe3f9,0xf61f9b0f998b9c7,0x1f1cb5f2e9ccf55e,0xf62fe2f8bbc91c66,0x2a2df52f91a2df13,0xb980fa3f056905f9,0x80f6a3f990e62d68,0xb3f081c2df98b98b,0xb71f8d990db2df8b,0x8c4f00c4f97ffb8,0xf03f42f4d2df0d4f,0x1c91f91f4c1cbe2d,0xdf4c4c504c05097f,0xc383df5db842f802,0xdfcc57fc3fd3f4cc,0x3df0ecc5d0eccf53,0x5f52f85f93f72f89,0xfe4f70a3df5d71f9,0xf9c3df07d4ff4f75,0xf8d9060fdd3df075,0xf68b50952f3df7c3,0xf7b095067f4c834d,0x3f685f924df900e4,0xdf900f4fc24df092,0x34df95d3fe9f0934,0xdf9b0f8b95f47f0b,0xe9c34df724df9f14,0x77f57fa02df998b2,0x91f998b9b0f987f9,0xa3f23f4cd34df1e9,0xb4c4c95095a1f92c,0x2f05f1e4cdbdbfbf,0x644df8b08b7dbfbe,0x80f8b23fb3ffb950,0xfbfb4c4cc4f62fbc,0xfbf2f33f1e4cdbdb,0x62d68b9500fb50db,0x96998b966a54df1e,0x54df791c0db81c8b,0x42f03f5961c091ce,0x5fbbf0e655024df6,0xe3f1e6f0fb5fd2fa,0x2e98b998b94c981f,0x89faf3d98b913f1c,0xbcb55cbcb8893d1e,0x8cb958cb8cbcb00c,0xb94b1e89b24df998,0xfb805994b988989c,0xb0af1afbbb7fbbbb,0xb4dbb4d32fc12dfb,0xbbccbbcca7f0ecbb,0xd5fcb1ebbcce83df,0x4debeb7bb7bbcbcb,0xafbb5dbbbbcb9bbb,0x1dfe5fcb93fd7f1,0x3fe5fcb43f8d5f1b,0xb0ccba7fabc7f5b4,0xccb5b5b0ccb5b5ba,0x12dfbb04ff9f32f0,0xccbcb712df2ebb8,0x3fe7f7e90dfc5fcc,0xbb4d1b9b1b1b04f9,0xfbb43f5bebeb5beb,0x5bb12df1b2af1b04,0xab0e1b9b93fbbf3f,0x4d4dab1b1bbb4dab,0xdf812dfbbc7fabbb,0x2df16f24f14f9c92,0xf03a2df24f4af9d9,0xcbbbb451df79f92d,0x7bbeb77ccf83df7c,0x718fbbbb8814f8eb,0xb7bbeb7783f093df,0x7aa3df08b884af8e,0xbb0e7ba3df00b3df,0xbeb60ffd3df78bbb,0x8bbb88b78009eb7b,0x9589cb924f877877,0x89cb94b889a24df9,0x22df8b994b98b989,0x7f8b5af2d98b18f9,0x822dfa22df8b9ebf,0x9700578b9eb08f8b,0xdf164df808b064df,0xf5f98bf5f208bb22,0x32df142df0acf5f3,0x265dcc709042df0f,0x42df208b062661bf,0x28f9242df608b022,0xb4c0bdb1cfbfb4c,0xb998bfb90b0b4c0b,0xc91e0b90b0b990b0,0xb1e20b98b8b90b99,0xb88cbcb0b8b0b9b0,0x20bcaf22cb0bb0ff,0xfb90b9220bcb880b,0xc0b0b2298229fb99,0xf98b0b7af220b4d2,0xf61f7af998b0e9e0,0x89faf3d92542dfca,0xdff42df90293d889,0x52df782df8af2451,0xf092df4b552dffb4,0xcc5d82fa42df9b14,0xf682df8af9af879b,0xf492df982dfd5f28,0xdf8838fc42df8852,0x34f82f224fe5f742,0x98ba42df216f38f2,0xc42df98b9af4b2fb,0x24b268b34f0b4b0b,0x208b4b208b4b907d,0xba3f8bf7f8b8b9b7,0x2df9b0b0e29b0b27,0x980f68b2aaf9b2d4,0xb227b7b98b8b9552,0xbcb8820b0b9b2e20,0x9b88ebcbeb71f5dc,0xd0b4b0b058af884b,0xb0b4d0be2ffbfb4,0x2f05f42dfc4f0b4b,0x28052b62df281ff,0xb4b004d0bfb0e,0xcb873f5dcc0052df,0xb4d4d4b8b4b4bfcf,0xb4d4b91fae2df4b4,0x4b4b662df4b220b4,0x52df02e24b4b1e4d,0xc4b2913fe52df204,0xf62ffb0e024b97d9,0x80e64c6f42df552d,0x88cb0b88cbcb4c4c,0xcbcbb3f7dcbcb55,0xbaf4b088cb8cbcb0,0xbbbebbbcb79bcc5d,0xcfcbebbbeb72f5db,0xcc5d742dfcbebeb7,0x5d77bbbbdcf873f7,0x70e8eb9b8bbebc3f,0x83df85dcbcb82f87,0xf183df4b481df884,0x4b8cb9bcb4b89b57,0x4b4b48f9b9b8dcf8,0x42df852df9b952df,0x83df88cbcb48febd,0x8873f81ecb8885fb,0xc75d73f73f88cc5d,0xeb89b7052df89b7c,0xf293df7481dfbbbb,0x2df8eb7bbeb1e7d3,0x95f393dfcbcb88a4,0xb4b8cb9b89b7785d,0xcbbbbeb89af8ecf4,0x760f588bbeb771c1,0x4bdcf4b29a3df98b,0xdf225af20b05708b,0xb2f0f01fd52df852,0x8b362df8b08b008,0xb98b92922ecf9b0b,0x29b27b7b98b998b8,0xb952df9b92268f0b,0x8b00908b0e02299,0xb2362df2009b20e,0xb2008b1e294b222c,0x98b8b968f8bbaf08,0xb2c0b20b27b7b90b,0x27a1f8b8b9b220b9,0x92052860f57289b2,0x9b2b22df227668b6,0x3d4b221e3d552fcf,0x6bb64b00204b4b0e,0xdffcf8866bbeb776,0x5362df4b08b05262,0x4b9beb558b9b28b0,0x92c924b22009b9b2,0x4b92c992c1e92c4b,0x8f224b92e294d90e,0x988bbc9810f92295,0xdf98be34df58f4b2,0xba81dffb0b24bc62,0xe89b24df9988cb90,0x994b922989cb94b1,0x10f9452df23f]) Qo QG QI rfl (by decide+kernel)
def RT:=[M::A::I::C::KA,[M,A,I,C,Y,F,W],[M,A,I,C,Y,F,K],[M,A,I,C,Y,K],M::A::Hv::It,M::A::Ah::Ap::Ir,M::A::Ah::IX,M::I9,M::A::Ah::KG,M::A::Ah::Ke,[M,A,Aw,E,AG,C,F],[M,A,Aw,AG,C,F],M::A::E::Cs::Ir,[M,A,E,HD,C,F],[M,A,E,B4,C,K],[M,A,E,U,C,S,K],M::A::E::AB::Ke,M::A::E::AB::I8,[M,A,E,C,Aa,F,K],[M,A,E,C,Cw,F],[M,A,E,C,Cw,F,K],[M,A,E,C,Cf,F,K],[M,A,E,C,BN,F,D],[M,A,E,C,BN,F,K],[M,A,E,C,BE,F,K],M::MH,[M,A,E,C,AE,K],[M,A,E,C,AK,F,W],[M,A,E,C,AK,F,K],[M,A,E,C,Cy,F],M::K6,[M,A,E,C,F,S,DG],[M,A,E,C,F,S,Di],[M,A,E,C,F,S,W],[M,A,E,C,F,S,Ik],[M,A,E,C,F,S,AI],[M,A,E,C,B7,K],M::A::Ap::Ke,Cl::Jw,0xcf0fc000cf0fc::Iq,Ef::NE,Ef::K1,Ga::Dp::IF,Ga::Jz,0xffff0000ffff0::IF,0x3c003c003c003c::NC,E1::A8::IN,E1::MZ,Gg::MY,0xcc000c00cc0000::Jw,Gh::IU,P::E4::Lb,P::O::LM,P::O::A::Nw,P::Pw,P::Ad::LM,P::Ai::LT,P::Ak::Ol,P::Ak::H::Lb,P::Px,P::Ak::II,P::Ak::A::Mv,P::Ay::N2,P::H::C6::Iv,P::H::C6::A::L1,P::Lo,P::H::Py,[P,H,A,I,C,D,K],P::H::A::Cc::L1,[P,H,A,E,AB,Ar,D],[P,H,A,E,AB,D,K],P::H::Nc,[P,H,A,E,AG,D],[P,H,A,E,C,AT,D],[P,H,A,E,C,BP,K],P::MZ,P::H::Lv,[P,H,A,E,C,AI],[P,H,A,E,C,Ea],P::H::MV,[P,H,A,E,Aa,D,K],P::H::JN,P::H::A::Ct::Ir,P::H::A::Bi::Ir,P::NE,P::DP::Pp,P::LU,P::Ax::A::JZ,P::LV,P::NF,P::FA::Iu,P::Pz,P::A::I::OI,P::A::Aw::NG,[P,A,E,Bv,C,K],P::A::Op,P::A::NV,P::A::NW,P::A::OH,P::A::NX,[P,A,E,AB,F,D,AW],P::A::E::AB::LJ,[P,A,E,AB,N,K,G],[P,A,E,C,Ba,K],P::A::E::Pm,[P,A,E,C,D3,D,G],[P,A,E,C,EL,D,G],[P,A,E,C,AC,K,G],[P,A,E,C,F,BP,Q],[P,A,E,C,F,H6,D],[P,A,E,C,F,D,0xffff0fcfffff0000],[P,A,E,C,F,B8,Q],[P,A,E,C,F,AW,N],P::PA,P::A::Mb,P::A::NY,P::A::NZ,[P,A,E,C,BQ,K,G],[P,A,E,C,BH,N,G],[P,A,E,C,FW,K,G],P::LS,P::KT,[P,A,E,Aa,N,K,G],P::A::Bi::U::Jg,[P,A,Bi,C,K,G],Bz::CN::IN,Bz::NH,Bz::IK,Bz::LT,Bz::IP,Bz::Ku,[Bz,A,E,C,De,D,G],Bz::IU,[Bz,A,E,C,D,AW],E2::AL::IW,0xcc0fcf00000000::K6,E3::IU,E3::A::Mw,0xccc0cc00cccccc::Jw,CN::IK,CN::IU,PB,E4::A::E::AB::Ir,Gj::IK,Gj::Mx,Eg::IK,Eg::N5,Eh::H::J9,Eh::Jw,O::Ei::IT,O::DL::IT,[O,Ag,Ab,A,E,N,G],O::Ag::KZ,O::Ag::Av::Ix,O::Ag::A::MT,O::BB::LT,[O,R,A,E,AA,F,D],O::Ab::Ae::A::Jg,O::Ab::MU,[O,Fc,A,E,Bn,F,D],O::Ak::KZ,O::Ay::N2,O::H::J6,O::H::Ac::Je,O::Lo,[O,H,A,I,Bh,C,D],O::H::Mj,O::MZ,[O,H,A,E,D2,F,D],O::Mi,[O,H,A,E,Bn,F,D],[O,H,A,E,AC,F,D],O::Bb::KZ,O::Bb::L0,O::Dt::J6,O::J::Ac::I::Jg,O::J::Ac::Iu,O::J::Aj::Iu,[O,J,Aj,E,C,G],O::J::Av::Jl,O::J::NI,O::J::E::KJ,O::J::PC,[O,J,E,C,CW,D,G],O::J::My,O::J::PD,[O,J,E,C,D,W,G],O::J::KV,O::J::KK,O::J::K2,O::J::MT,O::J::KJ,O::Ac::Pn,O::Ac::MX,O::LV,O::AL::IP,O::PE,O::Aj::Av::JY,O::Aj::Av::Ix,[O,Aj,A,I,B3,E,C],O::Aj::A::MT,O::Fr::IN,O::DX::Iu,[O,A,Bm,C,D,Al,G],O::A::I::B3::Jl,O::A::I::B0::Jl,[O,A,I,E,Bv,C,D],[O,A,I,E,C,Ba,D],[O,A,I,E,C,AA,D],[O,A,I,E,C,BF,D],O::A::I::Nw,[O,A,I,E,C,D,Bw],[O,A,I,C,AC,D,G],[O,A,I,C,Cg,D,G],[O,A,I,C,BG,D,G],[O,A,E,C,FK,D,G],O::PA,[O,A,E,C,F,Al,Bw],[O,A,E,C,BG,D,G],0xf000f000fc00fc::Pw,Gk::IK,[0xf00fff00000000,A,E,C,F,CY,D],Do::Io,Do::Kh,Gm::Ld,Ei::I9,DL::Ln,DL::I9,C3::C4::Io,C3::IK,C3::Ji,[C3,A,I,C,AC,D,G],Gr::IK,CC::Ek::Io,CC::IK,[CC,A,I,C,Cg,D,G],CC::IP,CC::A::Aw::Jg,Ad::0xfcf0fc00fcf0fc::IN,Ad::El::Ix,Ad::Co::IN,Ad::Ab::A::KJ,Ad::H::0xfff0fff00fc00fc::Ix,Ad::H::IT,Ad::H::Pv,Ad::H::Je,[Ad,H,A,E,U,Y,D],Ad::Ol,Ad::PF,Ad::H::Jo,Ad::IK,Ad::H::Pp,Pw,Ad::Mi,Ad::LM,Ad::H::JN]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ua:LevelN true Ql 6 RT:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1278 [0x52df9b8bcaf22b5f,0x9eaf0b29b2ebaafd,0xb48f9b9298b98b8b,0x9224b0e201f99b29,0xf0b0b29220522daf,0xbbb242df0b0b4bf5,0xbbb0b0b4b771cfbb,0x5ffbfb3d1c7fb0b0,0xb0b3d0b4b774b0b0,0xbc0b0b4b0b20b0b4,0x14df07af58f22920,0xe0844df00744df8,0x2df062df2e0944df,0x9929252df162df35,0x50b0b20b0010f58f,0x4b98b5885928b920,0x8b900824b2299eb2,0x4b0e299b24b98b55,0x33f05552dffb0e29,0xcb08c2cafe3f1c52,0x81ecb588597fbccb,0xe52df4b0500884b,0x8b4b662df00eb08b,0xe88b8998b8b968f0,0x98b8b90e292299b3,0xe292299b8858585,0x99598b8b9205208b,0x92262df99b9b2995,0xfb9053e2dafeaf22,0xb220b9b5598b8b9,0x7b7b90b98b8b90e2,0xbf1e22c0b0e20b9b,0xc42f0d62df0550b,0x7bbca43df660c60b,0x505264df6bcd33df,0xb9b98b8b90e20b36,0xc26f7c6a899620b0,0xc0e978fa72df8807,0xbfdb65b43df7c367,0x3df64bf9981978f0,0x23df723df223df12,0xb0f2c933df833df6,0xf243dfe1f6c33dfa,0x2df0ea3343df7ce0,0xad7c99fb9ad97c97,0xdf7bf2c9567c99ad,0xec94b4b88937c243,0xb880e9ecec7c9988,0xe90eec9988ec94b4,0x33df6833dfc43df0,0x38bf872df61f7bf9,0x2df0bf62c643df2c,0xdb353dfc43df9a7,0x3df8b5b3dffc3df5,0xdf4c3df5c3df2c4e,0x990b2b2ba2bdbaf3,0x4df00b0b9fb0b9fb,0x991b0f1734df2c63,0xb0b9b8b90e20b7af,0xfaf672df9ac98b20,0xf44df878f99e44df,0x154df254dfbbf690,0xb0b9b8b90e20be0f,0xb72df558bfb98b20,0xbfb8b8bfbd72df8b,0x872dff72df10f998,0xdf2c9972df542df1,0xdb464df0154df364,0x964df5254df864df,0xdf0db6d54df354df,0xf3a0e9f54df01e54,0x364df864dfdb634d,0x10f61ff72df734df,0x90b9b0e20ba72df9,0xfa7ba37098b20b8b,0xc997b7b6c97c182d,0xb2aa226b2b98b6c6,0x182df221ea2a0e6,0x2d998b7c1bfa9a36,0x4df1365997b7b8b9,0x1f052967b7508ba6,0xdf9482df354b365e,0xdf8b582df2db6482,0x2df8a9bb1f98f682,0x20fb451df808af59,0xf782df8b4b0451df,0x7d7f2dff43dfe43d,0x2df8053dfbc8bbc8,0xc88aa0e8013df939,0xc0c52f692df880c0,0x3df4b2bf823df4b0,0x3df4b794b94b7b92,0xc7bbc8b78bf795d3,0x43f292df8a363dfb,0x5b0c953df742dfcb,0x3f0ccb5b5bab0c0c,0xcb5b5b882dfcb5b4,0xe8ab0c0c5b0ccb0c,0x5bd5fcbcb0ccbcb1,0xfa82df06f473df5b,0xb73df192df8a573d,0xf8f82df8aa73df9b,0x19b1aa773df5ba82,0x8e82df880e5ba81e,0x1e1e73df1aa85baa,0xa885b5b85ba1e0df,0x1aabaa82df114f88,0x4b0eab0ea583df0e,0x82df89b1138f4baa,0x92dfa81e0c1e8aa5,0x6f128f8583df28f7,0xa3df14f8a42df810,0xf1eb152f8c82df13,0x5ba80e1a9afad82d,0xa6b4af8a806f180e,0xa1e0c2d0ea9ba1e1,0x1d3dfc42df892dfa,0xf06f3d3dffba82df,0xf22bf2c3df954d3d,0x3dfd82df97b2c82d,0x24f82e1a5baa8aad,0xb18a0e85bfb15b5b,0xdf2fb124f8a991a5,0xf3df24f12924fe82,0x866865b5b680e1ab,0x6f092df8bf82df26,0xf8b392df2192df21,0xf2782df492df924d,0x92df692df899592d,0xb92df792df992bfa,0xa2df534df1110f0b,0x54df0044df9fb0b0,0x7b1c54df0244df9b,0x4c0507364b6da2df,0xdf1a2df1e4c1e04c,0x31e0bc2a2df66672,0xb0b4c771cfbfb4c,0x771cfbfb4c0b0b4c,0x2df80b0b4c0b0b4c,0x987c734a2df308ce,0x18a2df53087a2df5,0xe12bab2b7a2df4b,0xe14babab0b112b2b,0x2b4b0e0b8a2df4b1,0x1e14b990b2b2b0e1,0x7babab6690e0b94b,0x9ab17b6966164b61,0x2dfa98b4b0e62161,0xdfa8b99a2df6c66b,0xa26fa7b0c0c6c9b2,0xaa3f88fa7baa0c0c,0xcecec8b0ea0e0c0e,0xb2df4bfbecec66a7,0xb64b4b0eec4b80f7,0x38b94ba6fb6a8b94,0xb4b7bda2df064ba7,0xb66c69666c64b6a7,0x2df664b26f78bf98,0x664b2df664b26fea,0xa2df6aa2df68b2df,0x7ca38bf132dfb]) Qo QG QI rfl (by decide+kernel)
def RU:=[[Ad,H,A,Ap,C,D],Ad::0xffc0ffc0ffc0ffc::IN,Ad::BT::Ix,Ad::J::I::JJ,Ad::J::I::Jg,Ad::KZ,Ad::A3::IP,[Ad,Aj,A,I,C,G],Ad::Av::Pv,Ad::Pn,Ad::Av::Ix,Ad::NC,Ad::Bu::A::Jg,Ad::BK::A::JJ,Ad::Ca::Ix,Ad::A::Ez::Iu,Ad::A::Ez::JJ,[Ad,A,I,C,Aa,D,G],[Ad,A,I,C,Y,W,G],[Ad,A,I,C,D,W,G],[Ad,A,I,C,D,N,G],Ad::IP,Ad::MX,Ad::A::Ah::KJ,Ad::A::Ah::JJ,Ad::A::NI,Ad::A::Bd::Jg,Ad::A::Aw::Jg,[Ad,A,E,U,D,N,G],Ad::IU,Ad::Jw,[Ad,A,E,C,0xff03f000ff03f000,D,G],Ad::A::My,[Ad,A,E,C,D,AW],Ad::A::Nw,Ad::A::MT,Ad::A::Mv,[Ad,A,E,C,BR,G],[Ad,A,Ap,C,Aa,D,G],[Ad,A,Ap,C,AR,D],Ag::Bk::H::Is,Ag::H::Jn,Ag::H::I9,[Ag,H,A,E,U,S,D],Ag::H::J9,Ag::Mi,Ag::A0::IN,Ag::J::IR,Ag::Bc::IF,[Ag,A,Ah,C,F,N,G],Ag::Jt,[Ag,A,E,U,S,N,G],[Ag,A,E,AB,F,N,G],[Ag,A,E,C,F,BQ,G],[Ag,A,E,C,S,AI,G],[Ag,A,E,Aa,F,N,G],BS::Ak::H::Is,BS::Ak::II,BS::H::Ac::Is,BS::LU,BS::LV,BS::C7::Io,BS::A::Mk,BS::A::E::A6::Ir,[BS,A,E,C,D5,F,D],BB::H::Mc,[BB,A,E,C,0xf0fff0ccf0fff0cc,D,G],Ai::0xff0fff00ff00f0::Io,Ai::R::IP,Ai::H::IT,Ai::NE,Ai::Fk::IN,Ai::0xfff0fff00ff00f0::Io,Ai::J::I::Iu,Ai::KH,Ai::J::KK,Ai::KZ,Ai::AL::IP,Ai::Aj::PG,Ai::Av::IT,Ai::BK::IN,Ai::A::Bm::Iu,Ai::A::I::Bq::Jg,[Ai,A,I,E,C,EQ,D],Ai::Ji,Ai::A::I::MT,Ai::LW,Ai::A::FD::Iu,Ai::A::Bd::Iu,Ai::A::E::B4::Jg,Ai::Jx,[Ai,A,E,C,BH,N,G],E7::N5,DM::Jr,Dp::Ay::IF,Dp::H::Is,Dp::Ae::A::Ok,0x20a020a00000000::Jn,Ek::A::I::PH,CO::Jn,CO::Ac::Jh,CO::Mr,CO::Aj::Io,CO::Jo,[Gw,H,A,E,C,AE],0x3ff00f003ff00f0::Jx,Dq::Jw,GE::Pr,DN::Jp,R::H::C6::Iv,R::Lo,R::H::Py,[R,H,A,I,C,D,K],R::MZ,R::H::A::Ct::Ir,R::LU,R::Ax::A::JZ,R::LV,R::AL::A::I3,R::Bc::IW,R::NF,[R,A,I,C,AA,F,D],R::Pz,R::A::I::K5,R::A::I::OI,R::A::Kw,R::A::JL,[R,A,E,C,FO,F,Q],R::A::J8,[R,A,E,C,F,Ci,Q],R::PA,R::A::HC::Ip,R::A::Lm,R::A::Bi::I3,R::A::HE::Ip,C4::Ax::A::K0,C4::PI,[C4,A,E,C,FN,F,D],[C4,A,E,C,AC,F,K],GG::NE,0xccc0c0c00cc0000::LU,GH::Jw,CD::AL::IW,CD::M0,CD::Jw,[GI,A,E,C,CJ,F,D],GJ::IN,[GJ,A,E,AK,D,G],0xcfc0cfc00fc00fc::IK,Co::MK,Co::LW,Co::IP,Co::Le,Fb::IK,Fb::K1,0xcff0cfc0cff0cfc::Iq,[Ab,Ak,H,A,E,F,K],[Ab,Ak,A,E,F,Q],Ab::Lo,[Ab,H,A,E,Bi,F,D],Ab::MZ,[Ab,H,A,E,DB,F,D],[Ab,H,A,E,F,AT,D],[Ab,H,A,Ap,F,D],Ab::LU,Ab::AN::MU,Ab::Cp::IW,[Ab,Cp,A,C,AT,D,G],Ab::LV,Ab::Ml,Ab::Bx::IN,Ab::NF,[Ab,A,Cb,C,AT,D,G],Ab::A::Kw,Ab::A::JL,[Ab,A,E,C,F,D,F3],Ab::A::J8,Ab::PA,Ab::A::E::Y::LJ,[Ab,A,E,F,S,D,Q],Ab::A::Ap::Nn,Ab::A::Ap::JA,Fc::A::Hq::It,[0xf000fff00000000,A,E,C,Cw,F,D],A8::MZ,[A8,H,A,E,F,Af,D],A8::N2,A8::H::KS,A8::PJ,A8::KL,A8::Ml,A8::JT,A8::PK,A8::A::E::Be::Jg,Dr::Jw,Ak::H::Jn,[Ak,H,A,I,E,U,D],Ak::H::Jj,[Ak,H,A,E,U,F,K],Ak::J::Ka,Ak::J::E::I3,Ak::Ae::A::AG::Ok,Ak::PL,Ak::A::I::Mv,Ak::A::DZ::KY,Ak::A::Aw::AG::Ok,Ak::Jt,[Ak,A,E,U,F,Q],[Ak,A,E,C,BN,F,G],[Ak,A,E,C,D5,F,Q],[Ak,A,E,C,F,Bw],0xf0f030f0f0f0000::Io,Ff::PM,Bk::ML,Bk::II,[Ay,H,A,At,E,F,D],[Ay,H,A,Ho,E,F,D],[Ay,H,A,I,E,F,D],Ay::ML,[Ay,H,A,E,F,AT,D],Ay::Fk::Kp,Ay::KH,Ay::AF::Kp,Ay::Cp::IW,Ay::Ac::A::Aw::Ok,Ay::Ae::A::BZ::IZ,Ay::PE,Ay::Ml,Ay::Ae::A::Lp,Ay::A::BZ::E::IZ,Ay::A::CI::E::IZ,Ay::A::BA::J3,Ay::A::Cb::Ip,Ay::Jq,Ay::A::JL,[Ay,A,E,AC,F,K,G],[Ay,A,E,F,AZ,K,G],Ay::Ju,H::Fg::Io,H::DP::IG,H::A0::IS,H::Fj::Io,H::CE::Io,H::Fl::Jn,H::Pj,H::Bb::Jn,H::J::Ac::I::Ir,H::J::Ac::It,H::L8,H::J::Aj::It,H::J::I::JQ,H::J::I::L5,H::J::E::Lm,H::J::Mk,H::J::JX,H::J::LO]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ub:LevelN true Ql 6 RU:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1116 [0x7b7b6c97cea2dfaa,0x619abab98b6c6c99,0xdf6b9ab6ab69664b,0xeab16b16b6babfa2,0x42df4baa1e1a14b0,0x14b0eab16b0e16bd,0x2df29b4b9a2df4ba,0xab0b0b2df1b2dffa,0x14bab112212ab212,0x2df6caa2b2df4b0e,0xb4bab17babab8b0b,0xb2df1abf7f4baa17,0xdf8b0e1a1abab113,0x6164b617babab2b2,0x137b1619ab17b696,0x7b122666b66b217c,0xab6ab691e64b60e1,0xb1b2df9b26f11219,0x7f7baaf4b8b219b8,0x126b2ba3f7b10f1f,0xab22aa1e10e6b20e,0xab11bb2df1ab12ab,0xab2df4b121a14b0e,0x2ab2b1108f4baa11,0xb7c4b4babab0b0e1,0x66114b6ab0b120b0,0x94b1e14b9921260b,0xbf97ca6380f290e2,0xb110f7b2df88f50b,0xb6690bfb61e2b67,0x91e62d698b7c6a96,0x97b2df8b2df88f96,0x2123e60e9dd98b8b,0x94b1221214b99ab1,0xe94b4b99ab11910e,0x14b99ab10e211210,0xa2bea2df0e94b212,0xb7b7b90bfb92b2b,0x1fcc253df903df0b,0x1fdbc4fe2fa0fdb7,0x7643df6353dff2fe,0x19bf42df98f6881f,0xf98f0ac9e2f0971f,0x56db0581f00f2fc4,0xc3df9005dbfb2df,0xe0fb3e053feb2df,0x502c2df080b008,0x6c2df1d2df0e050f,0xdf1cc77c2dfdc2df,0xd4f0d2df5c2df8c2,0xc2df9c2dfcc2df11,0xc2df11f4c2dff3f3,0xfc2dfac2df2c2dfe,0x5c2df152df052df,0xd2df2d2df6c2df0e,0xc2df2d2df07c2df3,0xb1f009c2df0e08,0x68010dc1d2df3bf,0xdf572df07b2003f0,0xf072df6d2df05114,0x1c2df0058b007d2d,0xbabcba50cb0cbcb0,0xc0ebbcc0e04b4b00,0xcbbbbbcc693dfcbc,0x77bbbb7a2df4b70c,0xa8bbbbcc793df8cc,0x3df02d8d2dfcb3df,0xb860f77bbbb60fbd,0xdf053fa8bb889bbb,0x980e6cb69860f0e3,0xcb89cb0e8b889cb6,0x69681cb8cba1e8cb,0xf954df050014df3c,0x3e2df8d9060fdd3d,0x5e2df64e2df8d0ac,0x3df6e2df8b57e2df,0x19f3df8b50a91f53,0xdf8e2df4cfb9e2df,0xb3c2cdbae2df782,0x1f1a9e2df234df0b,0xdf50b009ae2dfeb9,0x4df0ebbaa7bb7854,0x34df7b4b3df7b62,0x58bee2df00e50fb,0x9fe2df550db50db5,0x866865b5b680e1a0,0xfa673865b5b0e1a6,0xbab0f2df7c4b0f2d,0xaa3e14b1eaba1e1a,0x6db600bc0452df4b,0x2df1e65f2df4f2df,0xf2dfc22df2f2df6f,0x33baa7b3f2dfbc35,0x13f7f2dfadb3b3b3,0x3f2df4b7d7d63b3b,0xfbbc8c10f6bf3df6,0x306bbf6524df90e6,0x3f20b0b3b0b3b3b3,0xcf2df3a8f08557b1,0x3df6559f2dfbf2df,0xd67d66003df0e6d2,0x558f2dfbf2df6af7,0xfbca8fe23dfbd2df,0xf2dfb8f103dfdd2d,0xfcf2df332df0e7de,0x9f2df28f2df2af2d,0xcf2dfbf2df2af2df,0x3df8d8fcc766a8f1,0x803df31f8503df60,0xa3df7da0e96503df,0xdf1503dfaa83df83,0xf3c2c5b44df00193,0x1803df703df0603d,0x71e0544df950e989,0xcd44df3c3c0324df,0xfdb0e3cdb1cdbbcb,0xbeb1edb6678f803d,0xb2e03c0600693c6d,0x800680bb1e0bb660,0xf60c03dfd03df9a9,0xf6a03df1e055904d,0xf006c03df960b03d,0x7d0e03df22f0113d,0x3df1eb09c8f7d0fb,0xfc8f91e0990090e0,0xf73b43df91e0013d,0x8db3b3b88635c43d,0xe3b83ba62ff43df,0xbcc7d30b3f3153df,0x2dfa53dfcb453dfb,0x4fcb313df1ebb1f,0x3df0ccbcb413dfbb,0xd0df72fb53dfcc46,0xfa63dfd63df04f80,0xdfccf73df513df6b,0x873dfbbbb8e8fb63,0xbbb8913df773e2df,0x83dfa87785bfbb8b,0x85bf8c3f973dfcc0,0x13dfe13dfcc683df,0xdf5d5bf57f783df9,0x83dfcc8683dfa713,0x4a3df8d13dfcbcb8,0xb0ecba85fc83df88,0xcbcb503dfa88a8a4,0xcbcbccd83df0e8cc,0x88a8]) Qo QG QI rfl (by decide+kernel)
def RV:=[H::J::E::CU::Ir,H::J::E::IX,H::J::Ja,H::J::Iw,[H,J,E,C,F,D,W],H::J::Jv,H::J::IE,H::J::I6,H::Pg,H::J::JQ,H::0x2aaa2aaa22aa22aa::It,H::AN::IG,H::A3::Io,H::A3::A::IX,H::Ax::A::K0,H::Ax::A::No,H::Ax::A::KA,[H,Cp,A,C,F,AT,D],H::Cp::Iv,[H,Ac,A,I,U,C,D],[H,Ac,A,I,A6,C,D],H::Ac::MW,H::Ac::A::I::MS,H::Ac::A::I::Ke,H::Ac::Py,H::Ac::A::Cc::Ir,H::Ac::I9,H::Ac::A::Bd::Ir,H::Ac::Nv,H::Ac::J9,H::Ac::IG,H::C7::Jh,H::AL::Jh,H::Ae::A::At::Ir,H::Ae::A::BZ::Ir,H::Ae::Jh,H::Ae::Je,H::Ae::Pc,[H,Ae,A,C,BE,F,D],H::Ae::A::No,H::Ae::A::Kf,H::Ae::A::I7,H::GT::Is,H::CQ::Ix,H::CQ::Iv,H::Eq::I9,[H,0x33f3000033ff0000,A,E,C,F,Ar],H::Bx::Io,[H,Aj,A,I,E,C,Ar],H::Aj::Jj,H::PN,[H,Aj,A,E,C,F,Ar],H::Aj::J7,H::Er::Io,H::A4::Io,H::Bc::Io,H::Bu::IS,H::Fr::Io,H::Ft::Io,H::CR::Io,H::DX::It,H::Fy::It,H::A::At::E::I7,H::A::Bm::JQ,H::A::Bm::N6,H::A::0xc0cfc0cfc0ccc0cc::It,H::A::FC::It,H::A::I::Bh::L1,[H,A,I,E,AG,D],[H,A,I,E,C,AT,D],[H,A,I,E,C,Ar,W],H::A::I::E::I7,H::Nm,[H,A,I,E,C,Ea],H::ND,[H,A,I,U,Y,D],H::PI,H::A::I::PH,[H,A,I,C,Y,Ar,D],H::A::I::Oo,H::A::I::No,H::Lc,H::A::I::KA,H::A::EA::Jl,H::A::EB::Jl,[H,A,BA,E,0xcf0fff0fcc00ff00,C,D],H::A::BA::JQ,H::A::BA::Kg,[H,A,Cb,C,F,AT,D],H::A::Cb::Ir,H::A::Cc::IX,[H,A,Ah,C,F,D,CL],H::A::Ah::N6,H::A::Ah::Pd,H::A::Hx::It,H::A::Bd::JQ,H::A::Aw::Kf,H::A::E::EF::Ir,H::A::E::AO::MS,[H,A,E,Bi,U,F,D],H::A::E::Br::KA,H::A::E::U::I7,[H,A,E,U,Aa,D],[H,A,E,U,F,AT,D],[H,A,E,A6,C,AT,D],H::A::E::A6::I7,[H,A,E,A6,Aa,D],H::A::E::EH::L1,H::A::E::0xf000ff0ff000ff00::Ir,H::A::E::Be::I7,[H,A,E,Be,F,Af,D],H::MG,H::A::E::HK::I7,H::A::E::AB::KA,[H,A,E,AB,F,BP,D],[H,A,E,AB,F,D,B8],[H,A,E,AB,F,D,Al],[H,A,E,AB,F,D,K],H::A::E::AX::KA,H::A::E::CU::KA,[H,A,E,C,HP,F,D],[H,A,E,C,HQ,F,D],[H,A,E,C,FK,F,D],[H,A,E,C,Cw,F,D],[H,A,E,C,0xf303f303f300f300,F,D],[H,A,E,C,CJ,F,D],[H,A,E,C,EM,F,D],[H,A,E,C,FP,F,D],[H,A,E,C,AC,F,K],[H,A,E,C,BN,F,D],H::PO,[H,A,E,C,AE,Ar,D],H::Jo,H::MH,[H,A,E,C,F,CX,D],[H,A,E,C,F,0xff0ff000ff0fff00,D],[H,A,E,C,F,ER,D],[H,A,E,C,F,FV,D],H::A::E::Oo,H::K6,[H,A,E,C,F,CA,D],[H,A,E,C,F,DC,D],[H,A,E,C,AT,Ar,D],[H,A,E,C,Ar,Af,D],[H,A,E,C,Af,H7,D],[H,A,E,C,Af,S,D],[H,A,E,C,Af,ET,D],[H,A,E,C,CA,D],H::A::E::HO::KA,[H,A,E,Aa,F,Ar,D],[H,A,E,Aa,F,BP,D],Mi,[H,A,E,Aa,F,D,B8],H::KT,[H,A,E,Aa,F,D,Al],[H,A,E,Aa,F,D,K],H::MV,B1::A::Hn::KR,B1::A::Bq::KR,B1::Nj,[B1,A,E,C,F,ES,G],C5::Jn,GL::Iq,[Fh,A,E,C,F,BP,D],Eo::A::E::Be::I7,Eo::A::E::No,Eo::JG,A0::Ac::IN,A0::A::E::0xcffccffccffccffc::Jg,A0::A::E::0xf00f0000f00f0000::Jg,[A0,A,E,C,D4,D,G],[A0,A,E,C,D,BI,G],[A0,A,E,C,D,Ih,G],A0::A::KV,A0::PP,A0::A::E::Nn,[A0,A,E,F,D,Ih,G],A0::Le,A0::A::Ap::IZ,DQ::Ji,0xfff0cfc0fff0cfc::Iq,CE::KL,CE::K1,BJ::Jp,BJ::Iz,BJ::NB,BJ::Jr,Fk::Iq,BT::Kn,BT::JG,Fl::Jn,[Bb,J,E,D1,C,F],[Bb,J,E,C,FM,F,G],Bb::J::IR,[Bb,J,E,C,CB,G],DR::Jn,Fm::KH,Dt::J::IE,J::AF::Ac::Ip,J::AF::K2,J::A3::IB,J::A3::Ip,J::Ac::Av::Ir,J::Ac::I2,J::AL::I::Ip,J::AL::Iy,J::AL::Ip,J::Ae::I::Jf,J::Ae::I::Jg,J::Ae::ID,J::Ae::Ip,J::Aj::B3::I1,[J,Aj,E,C,Cx,F,G],J::Aj::IR,J::Aj::J3,J::Bc::IC,J::Av::IE,J::Av::L5,J::I::I5,J::I::Iw,J::I::PD,J::I::E::OI,J::I::KJ,J::I::N7,[J,I,C,Y,D,K,G],J::I::IJ,J::B3::It,J::B0::It,J::Bq::Iy,J::JO,J::E::Ny,J::E::Lm,J::Kq,J::E::D1::Ir,J::E::0xdf5fdf5f00000000::Ir,J::Np,J::JD,J::I5,J::E::C::Mz,J::E::C::FM::IZ,J::E::N7,J::E::C::Cx::IZ,J::MM,J::JE,J::Mm,J::I0,J::JH,J::L2,J::Iw,[J,E,C,F,D,0xffff20a0ffff20a0,G],[J,E,C,F,D,F0,G],[J,E,C,F,D,Eb,G],J::Ky,[J,E,C,F,W,N,G],[J,E,C,F,W,Eb,G],J::JF]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uc:LevelN true Ql 6 RV:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1598 [0xf89a2df84b7893df,0xe93dfccd83df5a3d,0x7513dfccb93dfd3f,0xdf7cc70a3dff93df,0x3df795f2c2df8613,0xdf77bbbbe03dfa81,0xbbbb83f1a3df8e13,0xf453dfcca8513df7,0xcc5a3df1e8cc883d,0xbbbba8712df313df,0xc4b677bbbbccdb77,0x8f2df2c2c4b3dfa7,0xc77f0f5b3df0c0c,0x997b7b6c9936f71e,0xdf36f98b6c6c7b7b,0xf333dfab3dffb3f2,0x3df433dfbb3df931,0x3df06c3dfbb3dffb,0x13df323df633dfeb,0xf1c3dfdbfb3df8b5,0xf2c3dfa0fdb0b33d,0x9f33df3c3dfad33d,0xb9900bb97007bb00,0x3df4c3dfe1fdbbbb,0xbf5c3df6af3dfa24,0xdf006c733dfdb4b7,0x3df7b7b0613df9c3,0x98b0813df6c2c0dc,0x7b997b7b9cc3df6c,0xc6c713df6c2c7b6c,0x8f2c8b0fb8b998b6,0xb997b7b6c99f2dff,0xf523df98b6c6c2c7,0xbbbb8b950bb0af2d,0xcb98bbbbb9977bb9,0xecbaa1ffc3df77cb,0xe33df0d3dfa0fdb0,0xf823df534d3df08a,0x8d9ed3df9913df60,0xe3df0cf3dfa8b5bf,0x9554e3df578060f3,0x75860f9e3dfc1f50,0x7b3b3b77952f3df0,0x563b3b7b73b3b997,0xdf6677bb6009f3df,0x66c691e6bbbb6014,0x7b6524df667b6ec,0xa90caa99a9aa0c90,0x8faa991ea9a90c0c,0x9c44dfe13df07b5d,0x1e8cb9a7b59e8f6c,0x8989cbcba94b8899,0x8991e8cb99a99aa8,0xaa88989cbcba94b8,0xaa99a7baa6c99a99,0xcaa7ba98b6ca7b6c,0xf24dfa2a1dfaa0c0,0xea7ca2e0c0ea23f,0x4df31f31faa0f2df,0xfb64dfa8a2df4b03,0xdf02c2c843df334d,0x4df704dfed2dfbf2,0xf2c2c7b7b8d2dfe2,0xe2dfb23df6bf743d,0x2df2ce62dff23df0,0x3df2c633df7b7b43,0x3df77bbbbcf2df23,0xbbb77b5f634dfa83,0xdf26fa77a70ebbab,0xbcba991e8cb9a933,0xba991e8cb99a8898,0xcbcba55cb98898bc,0xbbbbc8f7b9a99559,0xbb2c2c4ba33df1e7,0xda2dfa770ebb4bbb,0x8b705f044dff34df,0x7055444df0013df3,0x2dfd44df07b44df0,0xc6659fb77482dfa7,0xcec6ec6e44df4b6e,0x54b036f4b4b64be,0xc6f44df4b6ec6659,0x3db04b4b66ecec6e,0x6f8f233dfa8f59fb,0xbcfbfb804dffd2df,0x33df2e2dfa23dfbc,0xdfa532dfbcf62df0,0xf7da8f523df7c233,0xef2df595bcbc043d,0xdf154dfe1fdb7c67,0x33f354df254df243,0xbf564df7d3623df7,0xbc097f0db657c7b,0x53333df654df0db0,0x553433df754df00,0x533df00854df07b,0x98b6a696866cb606,0xbcba991e8cb9886a,0x3b54df989a0e989c,0xb5f54df07b300db0,0xdf07095d54df0db7,0xf630730733df3e54,0x3df06b33df00a33d,0xbf33df5bcb8f7bb3,0x7b6c97d7bf33df37,0x733df98b6c6c997b,0x64df203df143df7b,0x123df7833df4b676,0xb67bf364df6464df,0xbbbb6bb6bbf6655b,0x6f44df5864df66a7,0xdf7933dfe3f964df,0xf6c23df4b66bc723,0xdfc33df632df133d,0xc4c050424df66223,0xf0e05424dfee2df4,0xdf054c0d62df454d,0x70c0c032943df454,0x590db4bfaa0ceb1e,0x552d90d43dfbc9bc,0xf9d43df9bc1e2d99,0xdf10e686868abf3d,0x3b0b3b3b552dfe43,0xb0b3362f898f0b0b,0xf130053df0b0b0e3,0x253df3c09b3f3ba,0x502edd0fddddd2c5,0xcdb05db3c903df00,0x54b9913058b001e3,0x77bbcc9192eab995,0xbbbb0cbbc5f993df,0xcbebbbebbbeb0ccb,0xf5dbbbbebeb983df,0x493df882dfcb1f2d,0x2dfbb5a2df5b9b1b,0x2df5b9b1b131df1f,0xfebeb5beb72fbb3c,0xcb0eeb5b5beb493d,0xc0c9beb5b5b983df,0x93dfbbcc413dfcb0,0xf4d0ebb7bb7bb5d5,0x71bcbcb982dfcb1a,0xdfccbbe53df2afcc,0xc2df8263df71be53,0x6f763df9bf673df4,0xdf1dcfa563dfa114,0x1fa2df171e1b1fa2,0x1852df71963dfa7a,0x1eb7441ebeb70e1b,0x1eb71b11eb1a82df,0x7513df706f1eb744,0xe63df6c9b173dfeb,0x9b75f6c5c2dfabf4,0x6b6b6c263dfb12df,0x13df6cc82dff63df,0xf1e0df2e9b273df6,0xbabeb16bab6b952d,0xb0e1563df116b4ba,0xf4b373df4b0e19be,0x6becfeb4eb4b713d,0xd82df116b4b0eab1,0xb4b4b1eb1813df4b,0xe8eb779b80ebbeb9,0xe82df8773e2df5d0,0x43e2df76c2df19b4,0xe5bc3f76c2df19b,0xa9b9b0e18eb88118,0xdfcc74b1f6b5bf8a,0xe0dfe63df4cc7d73,0xe1881e5b7c2df11,0xf373df1e0df0e1eb,0xdf5d4c11aaeb1e0d,0xc183df5d293df863,0xb93df973dfe93df3,0xfa73dfa63dfc73df,0x9bd73df1e0dfb73d,0x6bab16b57f11e0df,0x9b0e1a16b14b0eab,0x4baae73df4b0e19b,0x63df673df763df9b,0x6b16b48f283df9b9,0xb146f14bababebab,0xbbbeb4b6bf4b1e16,0x2df81e7cc5dbbebb,0xdbbebbb8bbbb88f8,0x8092df83e74e2df5,0xc2df16b88483dfeb,0xc6cbbebbbbbe4f78,0xbb4b4b192df4b77c,0xa93df8cc779bf71e,0x7a0ebb80ebb7a8cc,0x83df77d63df0e787,0xdfa8f32dfb93df86,0x76b7bb9bbbbb8783,0xdbbebbbbbaa9b9b7,0x292dfcbeb77bbcc5,0xcc93df771ebbebcb,0xf8053dff63df1aac,0xdfcc5d4deb4dcc85,0xb193df77392dfa83,0xcccd7f5d5d553dfe,0x71e5d492dfb83dfc,0x7b1f16b45d393df7,0xcc71b6a2df16b4cc,0xf16b4cc74a2df16b,0x4f8b1fabf1cc74b1,0xd592df8cbebcbcbf,0x77a81ecb6b477cc5,0xcc7b1fccd93df8cc,0xdfccc2f771ea1e0c,0xdfc5fc53dfe7fb53,0x2dfc83dfb63dff93,0xcc77603df0a3df69,0x1f16bcc70c2df1cc,0xb4cc7b1f16b4cc7b,0x1d2df1173df4b1f6,0xd2df1173df4d3f74,0x95f1273df83f71]) Qo QG QI rfl (by decide+kernel)
def RW:=[J::K9,J::E::IJ,J::MA,GO::K3,AN::A::Ou,0x30303f3f30303030::Io,AF::Ac::Po,AF::Ac::A::I2,AF::PE,AF::KL,AF::Aj::A::B3::I1,AF::Aj::PQ,[AF,Aj,A,E,Cx,F,G],AF::PK,AF::A::I::Kv,AF::A::B3::It,AF::A::B0::It,AF::N8,AF::N9,AF::Kb,AF::A::E::Mz,AF::A::E::Kv,AF::A::E::Cx::IZ,AF::A::Ov,BU::Jp,BU::Io,A3::Av::A::IX,A3::Po,A3::M1,[A3,A,C,AE,D,G],A3::A::PR,[A3,A,C,F,D,W,G],A3::A::I2,0x30ff30f030ff30f0::Iq,Ax::Ac::A::JP,Ax::A::Lf,Ax::A::Lj,Ax::A::PS,Cp::PT,[Ac,Av,A,C,AK,F,D],Ac::A::At::KY,Ac::PL,Ac::A::I::PU,Ac::A::I::Ny,Ac::A::I::Lm,Ac::MW,[Ac,A,I,C,AI,G],Ac::A::Aw::AG::Ok,Ac::Jt,Ac::A::E::U::JP,Ac::A::E::A6::JP,[Ac,A,E,C,D5,F,Q],[Ac,A,E,C,F,Ar,Q],[Ac,A,E,C,F,S,Q],[Ac,A,E,C,F,Bw],[Ac,A,C,AK,F,W,G],C7::Pz,C7::A::Ja,[Fo,A,I,C,AI,G],[Fo,A,C,AE,BR,G],AL::Av::Jh,AL::A::I::U::Jg,[AL,A,I,C,AH,D,G],AL::A::I::I2,AL::A::I::I3,AL::A::DY::Ip,AL::Jq,AL::Ow,AL::II,AL::A::C::Ce::IZ,Ae::C8::IW,Ae::Pn,Ae::GY::IW,Ae::CR::IW,Ae::0x3f3f3f0f00000000::A::BZ::Ir,Ae::A::BZ::AG::IZ,Ae::A::I::NG,[Ae,A,I,C,AK,D,G],Ae::A::I::KB,Ae::MX,[Ae,A,BA,C,K,G],Ae::A::0xccc0ccf0ccc0ccf0::Ip,Ae::A::U::IJ,Ae::A::U::KB,Ae::A::Be::Ip,Ae::A::Be::IJ,Ae::A::AB::Ip,Ae::A::AG::IJ,Ae::A::AG::Lp,Ae::A::Ox,Ae::A::PV,Ae::A::C::Cw::IZ,Ae::A::C::HR::IZ,Ae::A::Lf,Ae::A::Ou,Ae::A::Mn,[Ae,A,C,F,AZ,K,G],DT::Ow,DT::PT,0x333c333c333c333c::IW,CQ::A::Iy,[Eq,A,Ah,C,F,N,G],Bx::Ji,Bx::IP,Du::JT,Du::Jq,Du::Iq,C8::Iq,C8::IW,[GV,A,Cb,C,F,AT,D],GV::Kn,GW::IW,Aj::DU::PG,Aj::Bc::IF,[Aj,Av,A,E,C,Cx,F],Aj::Av::Jr,Aj::Av::Lb,[Aj,Av,A,C,Y,F],Aj::DV::KI,Aj::PL,[Aj,A,I,E,C,AP,G],[Aj,A,B3,E,C,AK,F],[Aj,A,E,Db,C,F],Aj::A::E::Ny,PN,Aj::Jt,[Aj,A,E,C,AK,K,G],[Aj,A,E,C,F,AR],[Aj,A,E,C,F,F0,G],[Aj,A,E,C,F,Eb,G],[Aj,A,E,Cx,AK,F,G],Er::PQ,DU::Ji,A4::Jp,A4::Io,A4::Jw,Bc::K7,Bc::M2,Bc::A::Hu::It,Bc::Iq,Bc::JI,Bc::Jz,Bc::PQ,Bc::M3,0x33ff33f033ff33f0::Iq,Av::ND,Av::PI,Av::Lc,[Av,A,E,Cs,C,D],[Av,A,E,C,AK,D,K],Av::Kn,Av::JG,Av::Lv,Av::JN,[Bu,A,C,AE,D,G],[Bu,A,C,F,0xff3cff3cff3cff3c,D,G],Bu::A::LA,[Bu,A,C,F,D,0xffff3c3cffff3c3c,G],Bu::A::ID,BK::Oa,BK::M0,BK::Jw,BK::A::K9,0x3f0f3f003f0f3f00::Iq,Fq::Le,GY::Kb,0x3f333f303f333f30::Iq,CF::Jp,CF::Iz,CR::M3,0x3f3f3f303f3f3f30::Iq,Ca::Kn,Ca::JG,DV::Jp,FA::I::Iu,A::At::Kw,A::At::JL,A::At::JM,[A,At,E,AA,F,S,D],A::At::Oy,A::BZ::Aw::Ip,A::BZ::PW,A::Ey::E::Kx,A::Bm::I5,A::Bm::L2,A::Bm::Iw,A::Bm::Mw,A::0xc0ccf0fcc0ccf0fc::IC,A::Ez::MA,A::Ez::IB,A::0xcc000c00cc000000::Iw,A::I::A9::It,A::I::B3::Kg,A::I::B0::Kg,A::I::Ah::K5,A::I::DZ::JZ,A::I::Aw::NG,[A,I,E,Bv,C,K],A::I::E::AO::L1,[A,I,E,AO,C,D,K],A::I::Op,A::I::NV,A::I::NW,A::I::OH,A::I::NX,[A,I,E,C,Bj,F,D],A::I::Nz,A::I::Kw,[A,I,E,C,Ba,K],A::I::NA,A::I::JL,A::I::E::Pm,[A,I,E,C,AC,K,G],[A,I,E,C,Cx,K,G],[A,I,E,C,F,D,DF],[A,I,E,C,F,D,DH],[A,I,E,C,F,D,CM],A::I::J8,[A,I,E,C,F,Q,W],A::I::JM,A::I::Mb,[A,I,E,C,F,W,CM],A::I::NY,A::I::NZ,A::I::HB::Jg,[A,I,Ap,C,AR,D],A::I::Ap::LE,[A,I,U,C,AC,D,G],[A,I,U,Y,D,N,G],A::I::Be::IJ,[A,I,C,Aa,D,K,G],[A,I,C,FN,AC,D,G],[A,I,C,CJ,D,G],A::I::N0,A::I::Lf,[A,I,C,BN,D,K,G],[A,I,C,BN,D,G],A::I::PW,[A,I,C,BE,D,K,G],A::I::Nl,[A,I,C,HY,D,G],A::I::Oy,[A,I,C,Cy,D,G],A::I::C::Y::LJ,[A,I,C,Y,AI,G],[A,I,C,Y,BR,G],A::I::Lj,[A,I,C,F,0xff33fc30ff33fc30,D,G],[A,I,C,F,AY,D,Q],[A,I,C,F,Id,D,G],A::I::Nk,A::I::PS,A::I::AC::AK::IZ,[A,DY,E,C,F,EQ,D],A::Hs::Iw,A::A9::It]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ud:LevelN true Ql 6 RW:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1569 [0x8f5d119beb0e4deb,0xababeb16b5d0eebd,0xbe8f4baa6b16b14b,0x16b14b0eab16beb4,0x7f79b4b4b19b10ea,0x94c1e04c91624df6,0xdf76d3df8b96698b,0xf077d3df7a3df8a3,0xb12b563df97bca3d,0x63f7b9519760f507,0x3df7a3dfca3df46f,0xdf7ac57058a3df76,0x1052b0579a3df5e2,0xb863df2b3df51295,0x3dffa3df8b0b3dff,0xdf1e02c8b404df65,0xb172dfea3df8bda3,0xb8b8e2df8b732df8,0x2df18b1b3df8b8bf,0x771bebeb0b2df10b,0xf219a10e1b15af7a,0xe6b26b101f99963d,0x1e13b3df217b0ea0,0xdf7190e21b2df122,0x1eb21b2df15afd52,0xdf7197a77a171e1b,0x3df2d92c90e05822,0x29f0f42c92d2e94b,0x9854df1136f2b97b,0x3df0b63df8dd54df,0xf09bf63f534df97b,0xdfe24dfb64dfdb3d,0xf2ceb3df6c3dfd63,0x34df334df2c304d,0xdf7c3df824df1e2c,0x3df272df8b3dfa63,0xdfeb3df99d22df9b,0xab0e92bfab3df6b3,0xab1199119134df19,0x4df10e94b1e14b99,0x8c44dfacdb0070a4,0x50ab3dfbc5654df0,0x44df5bb3df5754df,0xc3df91c3dffb3df4,0xd00e0b66002d0b93,0x4df071000b0b0e02,0xb98c3df8003c2c43,0xb1199119134df19a,0xe120e94b1e14b99a,0x21994b94b99ab220,0xdf8b0e63df6c9911,0xdf9b900abf962f63,0xf702273df08b173,0x2d92d0055002d90a,0xb12b2e099c3df660,0xe94b17b4b917bab7,0xe19eb373df1ab110,0x97b1997b11007b20,0x1214b99eb0e12ab2,0x14b90bab110e94b1,0xf97b2907b12b94b2,0x9f8f2b07b202e43d,0xf07b2523df2b97b2,0xdf02e8b997b9623d,0x8b0e0bc3df8bac3,0x21e52df07b0723df,0x7b2007b007b0e10,0xa1f760b664b6ab0b,0x3df0b573df7344df,0x3df0b0b534df0bff,0xdf832df0b473df5d,0xdffb0b3d3dffb2d3,0xdf0b0b823dffb1d3,0xf76d3df7d3df673,0xf0b2b8d3df30053a,0x3dffbfb9d3df932d,0x853df94fb90b0b92,0xf922aa0e6b22b16b,0xdf60f59ad3df773d,0x2df18b48b60f7671,0x82d2df18b460f72d,0x11eb671df915b5b9,0xa91e190e5b19885b,0xb1b19ebeba8b8b7a,0x2df18b11a1441b11,0xdf3e3df2ccf3df2b,0xf8d2c0873df8dbd3,0xdfbd3df3e3df973d,0xdfbbbb2860f59a73,0x5bb8bbbb8960f1e3,0xb8960f2e3df80db5,0x3dfdd3df3e3dfbbb,0x557abb80ebb78ed,0x3df042df3e3df8ac,0xb0b80bcb0b952aed,0x1460f0e5cbcb0b80,0x14b90bab0e1460f5,0xe3df099b73df94b2,0xbd3dfbe3dfc73dff,0x7ef3dfd53df6b3df,0x60f0bd3df7e3df97,0x6e3df372df5e3df0,0xf7b3dfce3dfa32df,0xdfde3dfa92df8e3d,0xe0760f99050e9703,0xfd73df4f3df91940,0x493f3dfcd3df5956,0x6f11011907400905,0xf991f3df90f3df95,0x9956f1e99e2df956,0xab1199aa17b4b940,0x7b19ab7babe73df1,0xd3df8a3df6f3df11,0xd2df4b17b4bab2c6,0xb117f3df1abeb4b8,0x7b17a3df1abebaba,0xe5ba5b1882ceb0e1,0x4b17b4b97b4aeba0,0x7b19ebabab17b0e9,0xbeb0ceb0ca7b17b1,0xab19917baa4b9aae,0xb66b26a7b97b19ab,0xdf8f3df7221e1666,0x1224508b20fcf624,0x3df50f73df6c0db0,0xbab99554b97b408f,0x3df3c53f07b19eba,0xc90caa2c5cf3df08,0xb0b3ea2b2b0c990,0x3df9f3df905991ea,0x362df0740262df8f,0x221524df50bbf660,0xdf53f506a3df3c11,0xdf934df0383dfd64,0x24b8b988724dfdd3,0x98b91e2880e5899b,0xdf8cb8d8cb8294b2,0xcbcb8b4b8bcb8483,0xa3df8e34df84b898,0xb6e2df8b4b8b8b89,0xb0b583df8b4b4b8,0xf9919210f2c0e03c,0x20b99b8b920e4b58,0xf98b294b290e294b,0xed3df783df90683d,0xdffc883dfa9cc3df,0x2df66b83df962a83,0x3df9c83dfb24df1a,0xdf99ab3dff24df8e,0xf9e3df0d83df8803,0x6f83dfe64df9bb3d,0xdffd3df08b5aa3df,0x3dff64dfa24dfc92,0xdf8bba3df064df09,0x4dfd92dffd3df0b3,0xeb0b205193df9ba2,0x29eb20b99b8b920e,0x74df98b2992eb0e,0xd8b50b3df8b293df,0xfb8b1b3df5393df8,0xb104df183dfc64df,0xbcf124df8bb04df8,0xf0e8bfa3df8b8bfb,0x92998b2c8b8bae2d,0x174df912671df99b,0xf53f00e3df0793df,0xe3df0a93df3ccb3d,0x93df3cdb3df53f02,0xceb3df53f3e3df0b,0xb5f3df00b0d93df3,0xe3df0e93df274df0,0xe3df0f93df2d2c5b,0xa3df3c2c4e3dfc,0x9c3df2f3df0de3df,0xf3e3df1a3df374df,0x123a3dfeb3dfbe3d,0x119fb3dfc1f5a3df,0xb0b3e14b990b90b,0xc990caa90e0b94b,0xab11993ea2b2b90c,0x9aa1121214b99ab2,0x123f110f134df0b9,0x4df233dfd43df7b2,0x4dfcaf10f933df73,0xf4b5e14b4eab1113,0xf4bfe2df4b11333d,0xf22c7d3df474df10,0xababeb1eab11662d,0xdf4beb234df5e14b,0xf68f12b6beb4b533,0x90b118d2df7b574d,0xaf9b22aa3e14b992,0x8b99299b283df9be,0x20e98b92998b2922,0xf24df3cdaf90e299,0xb99ab9ab112c88f7,0xab112e90ea3e1914,0x213b3df214b99ab2,0x3df6b992990ea1e1,0x1774df1ab674dffc,0xdf14bababebabab1,0x633df4b112121ca3,0x4dfb5f734df4eb4b,0x53f50163df3c0b87,0xf063dfdf3df0c3df,0xdf214df753df204d,0xf55b32df514df472,0xd34dfdd3df00a34d,0xc34df9b34dfbe2df,0xdb2df9]) Qo QG QI rfl (by decide+kernel)
def RX:=[A::A9::IE,[A,EA,E,C,D,AW],A::EB::Iw,A::EB::Nw,[A,BA,E,0xcf0fff0f00000000,C,D],A::BA::My,A::B0::Kk,A::B0::IM,[A,Cb,C,F,AT,W,G],A::Cc::Iw,A::Ah::0xcc0cffff00000000::Ir,A::Ah::I5,A::Ah::Iw,A::Ah::J8,A::Ah::Bv::Ir,A::Ah::PU,[A,Ah,C,Ba,F,D],[A,Ah,C,AA,F,D],A::Ah::C::Mz,A::Ah::N7,[A,Ah,C,F,BF,D],[A,Ah,C,F,AR,D,CL],[A,Ah,C,F,AR,D,Al],A::Ah::JZ,A::Ah::PX,A::Ah::MB,[A,Ah,C,F,D,Bw],[A,Ah,C,F,AP,CL,G],[A,Ah,C,F,CL,N,G],[A,Ah,C,F,N,K,G],A::Ah::IJ,[A,Ah,C,FX,D,G],A::Bd::I5,A::Bd::Iw,A::Bd::IJ,A::EE::KY,A::Aw::JL,A::Aw::HA::Ke,A::Aw::HF::Ir,A::Aw::Ox,A::Aw::Lf,A::Aw::PW,A::E::Bv::AB::Ir,A::E::FG::JZ,A::E::B4::JZ,A::E::0xcf0f0000cc000000::Lm,A::E::EF::I3,A::E::AO::IX,Jt,[A,E,AO,C,F,D,W],A::E::AO::N6,A::E::AO::KG,A::E::AO::Pd,A::E::AO::MS,A::E::D0::Kf,[A,E,D0,C,F,Al],A::E::Bi::JP,A::E::HF::Ir,[A,E,U,C,Ba,F,K],A::E::U::Ox,[A,E,U,C,F,Q,Al],[A,E,U,C,DC,D,G],A::E::U::Y::LJ,[A,E,U,F,S,D,Q],A::E::EG::Kx,A::E::HI::Ip,A::E::EI::Ir,A::E::EI::KG,Pu,[A,E,Be,C,Af,AI,G],[A,E,Be,C,ET,D,G],[A,E,AB,C,F,BF,D],A::E::AB::IJ,A::E::AB::Mz,A::E::AB::Kv,[A,E,AB,F,FW,D,G],A::E::AB::LJ,[A,E,AB,F,N,K,G],A::E::0xf033f030f033f030::Ip,A::E::0xf0ccf0fcf0ccf0fc::Ip,A::E::Dc::JP,[A,E,Dc,C,F,N],[A,E,AG,C,HN,F,K],A::E::AG::Ox,[A,E,AG,AC,F,K,G],A::E::AG::Lp,A::Nz,[A,E,C,Ba,Ce,F,D],[A,E,C,AA,Ce,F,D],[A,E,C,AA,F,BI],A::NA,[A,E,C,AA,F,AI],A::E::C::EL::IZ,A::E::C::Aa::LJ,[A,E,C,Aa,Af,D,G],A::E::C::HQ::LJ,[A,E,C,Cw,F,N,G],A::E::C::0xf0fff030f0fff030::IZ,[A,E,C,Bn,F,W,G],[A,E,C,Bn,F,AI,G],A::E::C::Ce::LJ,A::E::C::0xf303f300f303f300::IZ,[A,E,C,CJ,S,D,G],A::E::C::0xf333f030f333f030::IZ,[A,E,C,HR,Af,D,G],A::E::C::Cf::LJ,[A,E,C,AC,F,Q],A::E::N0,[A,E,C,AC,F,AI,G],[A,E,C,BN,F,N,G],[A,E,C,Cx,F,W,G],[A,E,C,AE,Y,FU,D],A::E::C::AE::LJ,[A,E,C,AE,AR,D],PO,[A,E,C,AE,D,AW],[A,E,C,AE,D,Q],[A,E,C,AK,F,D,DF],A::E::C::AK::LJ,A::E::Nl,[A,E,C,AH,F,D6,D],[A,E,C,AH,DC,D,G],[A,E,C,F,D6,D],[A,E,C,F,Cz,D,AW],[A,E,C,F,Cz,D,Q],[A,E,C,F,CW,Bw],[A,E,C,F,CX,AR,D],[A,E,C,F,CX,K,G],[A,E,C,F,0xff0fcf0fff00cc00,D],[A,E,C,F,CY,K,G],[A,E,C,F,0xff0ff300ff0ff300,D,G],[A,E,C,F,0xff0ffc0cff0ffc0c,D,G],[A,E,C,F,AT,Ci,G],[A,E,C,F,AT,W,G],[A,E,C,F,AT,AI,G],[A,E,C,F,Ar,Ea],[A,E,C,F,ES,N,G],[A,E,C,F,B7,D,Q],[A,E,C,F,BP,Il,G],[A,E,C,F,FV,D,Q],PY,[A,E,C,F,BQ,K,G],[A,E,C,F,CA,D,Q],[A,E,C,F,0xff3fff0f33330000,D],[A,E,C,F,DD,D,Q],[A,E,C,F,0xffcfff0fcccc0000,D],[A,E,C,F,0xfff00f00fff00000,D,Q],[A,E,C,F,S,D,F3],[A,E,C,F,S,Q,Al],[A,E,C,AR,Af,D],[A,E,C,BG,K,G],[A,E,C,Af,0xff3fff0f00000000,D],A::E::Nk,[A,E,C,Af,AI,G],[A,E,C,CA,D,Q],A::E::Aa::Nn,LS,KT,[A,E,Aa,F,N,K,G],A::0xccfcccf0ccfcccf0::Ip,A::Ap::PV,A::Ap::OJ,A::Ap::JZ,[A,Ap,C,F,D,Bw],A::Ap::I2,A::Ct::PV,A::AO::IX]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ue:LevelN true Ql 6 RX:=levelStep_fast (nl:=672) (nx:=QK) (decHints Qr 1021 [0x8892ea0c998b90e0,0xb99dd98b953f5099,0xe9888b0e97e3df98,0xb90b0b558890bcb0,0x80560b0b558890bc,0xbb88b78bbbe34df8,0x57e2df8b78bbbeb,0x16f8eb0e78778b50,0xdf1c3df050258595,0xbbb0b0b4bbbbb8c3,0x4df500b0b1e7a0ff,0xb244df0b02c3df04,0xffbbb0b0b4bbbbb0,0xa4b1eaba0b0b77a0,0xb0b4cfb4c34f4b1e,0xb4c0b0b771cfb4c0,0x70efb1c4cfbfb4cf,0xb4ba0f7a0f7fbfb7,0x77a0ffb4d0bfb4d2,0xdb2e3c244df144df,0x77dbdb0d3dff34df,0xc0b0b3c2b12bdb1c,0xdb0b144df0edb3c3,0x327373db0b770b0e,0x4babab0b2bab05f3,0xbab0b0bd33df4b21,0x344df214babab0b2,0x950b0be33df4b0b,0xab0b3c3dfec3df05,0xbf33df4b11214bab,0xe0a14df9004df0b0,0x5909824df00e50,0x8bfb2c58b95eb2df,0xe92c4b90e03d93d,0x744df7099de2df90,0x790e0bb9bb9704b0,0x4dffbc04df000e70,0xdf0e08b8b2c99022,0x1a44df08b0fb0944,0xe700b080e1f05400,0xebb80ebb76b2df80,0xe076c3df700557a0,0xb7113dfa0dc3df75,0x3df7787a0ebb80eb,0x2d050bb9bb00776c,0x90bf9665592d92d9,0x75f2dfd44df99009,0x5570790e0bb9bb9,0xf0507d2a2df9c050,0xbf24df9c03df153d,0x326f43dfbc7b2df8,0xcfbfb4cfb4cb62df,0xfb00db00fb924df4,0xcb81ecb1e0fbfb66,0xe81c5005004b80e,0xa43df043df94b255,0x1f243df9529e1f05,0xdf354dfdb2e3c0ee,0x33fdb1c77dbdb4c3,0x544df9900e3c205,0xdf0506f2dfdb050e,0x1e0644df00e4cfb2,0xe0844df4d2df0055,0xf0a44df0e0944df0,0xdfa04df1e2df504d,0x164df2e0d14dfcd2,0x506620fd2e0f92df,0xf51e0914df6d04df,0xc55e0e14df8be04d,0xfafb24df01e4c1,0x4df343df52e0fbfb,0x97f627bf509766e4,0x5a12eb2080702405,0xf6f04df6604df120,0x4df0096e22dfb14d,0x4df0703e54b3df03,0xa074004234df0813,0xbcb6ad2df0508fb6,0x82ecb8698868669c,0xa0c698b99883e64b,0xe9dd98b6960ea4e6,0x2df98b9896699661,0x170509770609669d,0xffb314df91e0952a,0xfbc24df0fbfb414d,0x3c3c0bdb33e05566,0xb0bdbdb0b90edb,0xcbcb8c54df3db0b0,0x1240320e0550cbdb,0x8a4b80cbdbcbcb89,0xe9db802df33e00e,0x3dfdb0434df00505,0x550e00bdb90530,0xb900550b1e00b93c,0xb2b2b552b2b90bf,0xb1194b214b99ab0b,0xb551e2b90bfb994,0x2121214b99eb120b,0xb90e14b99ab0e94b,0x9434df9dd98b0e94,0xb8b9403df054df0e,0xbec0bfb60e98b7b7,0xdf614df60b2b62b2,0x1df66aa032df6c32,0x4dfd32df714df6c2,0xb3df634dff22dfc1,0xe44df5c3df964df5,0xf8c734df1e68b2df,0xb11992b14b990be3,0x98b1328bf90e0b94,0xb8b97f2dfdb2e93c,0x90b1e93c90b997b7,0x97b7b0b90b0b990b,0xa29214b99ab90b0b,0xa0c0c2643df9921a,0xb2df0ea77db70e0c,9]) Qo QG QI rfl (by decide+kernel)
def RD:L LN:=((RS++(RT++RU))++(RV++(RW++RX)))
theorem QH:LevelN true Ql 6 RD:=(LevelN_append (LevelN_append T9 (LevelN_append Ua Ub)) (LevelN_append Uc (LevelN_append Ud Ue)))
def QL:=toC16 RD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem QJ:1447=RD.length:=by decide+kernel
def RY:=[EW::P::IN,EW::Ji,0xfc000000fc::Lq,Z::P::Io,Z::P::Kh,Z::MO,Z::O::Kh,Z::Ms,Z::Ag::Jr,Z::Ai::Io,Z::R::Io,Z::Nt,Z::NJ,Z::PZ,Z::AL::Io,Z::Lr,Z::A::At::IE,Z::Jp,Z::M4,Z::Oz,Z::Kj,[Z,A,E,U,C,F,D,N],[Z,A,E,AX,C,F,N],Z::JU,Z::Mo,Z::M5,Z::Iz,Z::IH,Cj::Kj,Cj::P0,[Cj,A,E,U,C,F,AI],Cj::KU,AU::KH,AU::J::KR,A1::Jp,A1::LQ,A1::J7,0x3f3f00000000::Lr,By::M::MO,By::M::Iz,By::O::IK,By::O::Ld,By::O::LX,By::O::Ju,By::H::Ac::Is,By::H::Iz,Dl::Ob,Dl::O::Ju,0xf0300000f030::P1,Am::M::P::Io,Am::M::R::Io,Am::M::Nt,Am::M::J0,Am::M::Iz,Am::Cl::Iq,Am::Gh::Iq,Am::P::Ak::IF,Am::P::IK,[Am,P,A,E,AB,F,D,G],Am::P::IU,Am::P::K1,[Am,P,A,E,Aa,F,D,G],Am::Bz::Iq,Am::Bz::IN,Am::E3::Iq,Am::PB,Am::Ad::Iq,Am::Lq,Am::R::M6,[Am,Ab,Ak,A,E,F,G],[Am,Ab,A,E,Y,F,D,G],Am::Dr::Iq,Am::KH,Am::A::Bm::IC,Am::A::EA::Iu,Am::IV,Am::Jx,Am::OK,Am::MY,Am::A::E::Cf::IZ,DJ::P1,DJ::IV,B9::M::Is,B9::Ob,B9::MC,B9::Jk,B9::IA,AD::M::P::Ix,AD::M::IT,AD::P::LT,AD::Lq,AD::Ag::H::Is,AD::H::IT,AD::LW,[AD,A,E,C,B7,D,G],AD::Ju,Dm::MO,Ck::F9::IF,Ck::Ag::IF,Ck::Oc,Ck::Ak::IF,M::Cl::Io,M::Gf::Io,M::P::O::Ix,M::P::Ms,M::P::Mt,M::P::Jh,M::P::Mc,M::P::M7,M::P::LB,M::P::Kh,M::P::IH,M::P::A::L5,M::P::Lb,M::O::Ms,M::O::R::Io,M::O::Nt,M::O::Ab::Ix,M::O::Ab::IS,M::O::PZ,M::O::J0,M::O::IT,[M,O,A,Ah,E,C,F,D],M::O::I9,[M,O,A,E,Ap,C,F,D],[M,O,A,E,U,F,D],M::O::JU,M::O::A::Jv,M::O::Kh,M::O::IH,M::O::Oh,M::O::JN,M::Ad::Io,M::Ad::Ix,M::Ag::R::Is,M::Ag::Ab::Is,M::Ag::Oq,M::Ag::KI,M::Ag::MI,M::Ag::Of,M::BB::Io,M::Ai::Io,M::Dq::Io,M::R::AN::Iv,M::R::Mt,M::R::A::At::Ir,M::R::Jh,M::R::Lw,M::R::IH,M::CD::Io,M::Ab::NJ,M::Ab::Mc,[M,Ab,A,E,C,D4,F],[M,Ab,A,E,C,F,D,BI],M::Ab::A::Jv,M::Ab::Lw,M::Ab::LP,M::Ab::IH,[M,Ab,A,E,F,S,D],M::Dr::Io,M::Bk::Io,M::Ay::Io,M::Ay::IH,M::B2::MI,M::Pq,M::Jn,M::AN::Iz,M::AN::IH,M::AF::J0,M::AF::Io,M::Ax::Iz,M::Ax::IH,M::CP::Iz,M::Ae::IH,M::Ae::Iv,M::Ae::NU,M::Pr,M::BK::Io,M::Fs::Oq,M::A::Hm::It,M::A::At::N1,M::A::At::IE,M::A::At::I6,[M,A,At,E,C,F,Di],M::A::At::Lz,M::A::At::IX,M::Or,M::A::CI::It,M::Ps,M::A::I::Kk,M::A::I::N1,M::M4,M::A::I::I6,M::LQ,M::A::I::Lz,M::P2,M::Jj,M::LR,M::Pt,M::Ln,M::I9,M::A::Bd::N1,M::Os,M::A::EC::It,M::A::Cr::It,M::Oz,M::A::Aw::It,M::A::Aw::Lz,M::Mj,M::On,M::Mu,M::A::E::U::IX,M::A::E::U::Kf,M::A::E::U::N6,M::P0,[M,A,E,U,C,F,D,N],M::A::E::U::Pd,[M,A,E,U,C,F,AI],M::A::E::U::Ke,[M,A,E,U,C,S,D],M::MJ,M::A::E::AB::Ir,M::A::E::HL::Ir,M::A::E::Dx::Ir,M::A::E::FJ::Ir,M::A::E::AG::Ir,M::A::E::AG::Ke,M::L4,M::LB,M::Md,[M,A,E,C,Cf,F,D],M::Me,M::Jo,M::A::Kk,[M,A,E,C,Y,F,K],[M,A,E,C,De,F,D],[M,A,E,C,Df,F,D],M::Mo,[M,A,E,C,F,B6,D],M::Mf,M::Mg,M::Mh,[M,A,E,C,F,AY,K],M::P3,[M,A,E,C,F,S,K],M::LP,[M,A,E,C,F,DG],[M,A,E,C,F,Di],M::J7,M::KU,M::JN,Cl::O::A::NI,Cl::O::IN,Cl::Lq,Cl::IK,Cl::CP::IW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uf:LevelN true Ql 7 RY:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 7356 [0x333dfad1e2b0e22b,0x2b0b2b7c2b2b222b,0xb9fb990b2b2ba0e,0x86df0c0ea0b0b9fb,0xc1ea91ea0e20ea7,0xb3ea2b2b0c990c9,0xb2b6b2b22991ea0b,0x62b4f3df12b1e219,0xb2262b7b2b22b7c1,0x29228b990e22b222,0xfc0fc011f90e298b,0xf0efc8b8b4f0dffc,0x4f0df4c4c4f0df35,0xf22df6e2f1cace0f,0xf5005994af1c52f6,0x1fb0f99e0f1e4f0d,0xb42f971f980fd2f6,0x93f24f67b43df8,0x1cedccfa3f9a22df,0xbdbfbfb4c4c7b3df,0xdf91c1c4c1c4c1cd,0x1c1c2af1af1c9032,0xd2fd4f1e4c500566,0x3dff2f03f81f661c,0xf05b12df98dbfb8b,0xfd08dfd05fd5822d,0xfd00e5fd08b007f,0xdd0e05e507f2e5fd,0x8d07f8d07f8d8b8b,0x8d07f07f8d07f07f,0xf8bc3f8bb3f8b75f,0x72ff2ff4fe4f8b42,0x55007f0634df50,0xe07f05001c507f5,0x85f058b0057f8d00,0x1df08c14df062f00,0xc4c501df1e0fb050,0x712df9993f501df4,0x1e05062f001c551c,0x66ccfd3f00e501df,0xdf6505062f2e095f,0xf64c6c80df2e6b31,0x7f65af0e61c6b31d,0xf6b31df4c4c5005f,0xf0f6966b31dfb31d,0xdf65050b3fa1f67f,0x1df64c617f2e6041,0x651c0e6c5f69604,0x41df6041df5560e,0xd81f0e6a5f6041df,0x9ed5df9972f87f67,0x9664c94c0e98b94c,0x5005e7f9922df91c,0x9a5f1c696998b94c,0x8b0e92d990908b0e,0x91c660e92d94c0e9,0x98b92d5590e095ac,0x8b0e9b0f0e967f9,0x16df008b0e02d079,0xf91c559002d94c9d,0x92d1e0812df9b22d,0x8b2e09802df6608b,0x4c1cdbdb2e8b4c4c,0x660e4c1c4c4c1c4c,0x5e9f1cc22df1c99,0x8b8b75ff9f966950,0xfac0d90dfac8b7db,0xeac0ac08d6df896d,0x90dfc2f0eac8b8b0,0xd90df20fd90df4cd,0xf3ed90df4c33f05f,0xe5f5991c661cfce0,0xf9f0ff3f55e3f0e0,0xd4f0af2c2c9e0f04,0x9d6dfc3f9c7f943f,0x97f20f75b6df8b0,0xdfb7fa02df00a7f5,0x851df0d3fd5f9802,0x851df008b0e07b90,0x851df9851df4c99,0x993f9a7f9551c0e,0xf00d7f009b7f661e,0xb17df1c90f4c4c57,0x1c4c4c1cdbdb1cbc,0x3af977f91c2e4c1c,0xc5661c1c61f0af1c,0xc61c14f6551c0e01,0xbcc17dfe4f15fbc1,0xf504c0bcb5f508db,0xf04c4c500550a27d,0x23f055d22df0e0d7,0x50501e62d695f005,0x6998b4c662d4c996,0x6963af669f3f690e,0x613f91f6618f08f6,0x1df08b950060556,0x357df157df0bc04,0x4c401df4c401df1e,0x9c4f9a7f00e401df,0xe06651c51ca3fd5f,0x92d985f1e05085f6,0x8b4c992d0e90908b,0x9fc6961c1e904f99,0x1e6951df650058b9,0x6951df8a0df65050,0x2df951df951df4c6,0xf61c1e614f6966c1,0x7f2e05005f4fe22d,0x47f9947f9e053e04,0xa1f9f9f1e047f06e,0x971f80f9c7f43f9,0x87f03fe22df15f3e,0xc1c58bccbcb054e0,0xcb8cbcb8cbcb0e81,0x8661c84b884b980e,0x8868866afbc80e08,0xbcbbc332df00e8bc,0x1c1cd17df8532dfc,0xecb8cbcb8cbcb0e8,0xf0e81c84b884b980,0xf2e02e81c6af332d,0xb7e0437df3e05a1d,0xcb8cb4ccb1c4b994,0xb94b1e05a1df08cb,0x132df4b9432df894,0x6e081c632df81e08,0x5b0df1b4d41bebfd,0x5b1a32f4da441b1b,0x832dfbb4d1b1b15b,0x1bf5feb1bbb77bb7,0xf32df0ca32df5b6e,0xb1e5bd32dfbb4d0c,0x5f1b932dfbb4d2eb,0xc0e1b042df0e1bf,0x2dfbb1e5b0cbcf4d,0x1e5b0cfe1b1ebb73,0xc32df2ebb5bb32df,0xf72c578bbbbb1e5b,0x1df7bb0e7ac6a6d,0xebbb8bb777af7bb3,0xe077878af760e7bb,0xe78779af82feb70,0xb8838f98142df8eb,0xdf0e6df7d42dfbbb,0xb0e783f7a6df7a42,0x7542df7bb301df7b,0xaaf0e7bbebbb8bb7,0xdf82feb787742df7,0x42df8eb0e7877c42,0x301df2e08838f982,0xf79977e0f27df5e0,0xbb8bb301dfbb301d,0x97971e0301df08cb,0x28ff42df83e08797,0x8b578bbbbbfd6e08,0xb0ebb77bbbb0e71c,0x74b74b790e7bbe,0x520204b4b7767eb,0xf308b00220200272,0x9b3df0794b3183d,0xe097b43123054b93,0x4b00508b0305df50,0x500bb550e0bb0050,0x33010a06036bbbb5,0x152df07b20352df2,0xdf97b29352df3123,0xf0fc7fc72146f252,0x1cdcf8b0b970172d,0x7d0b68028b267902,0x87270dd2df0ac720,0xb92c20baf9b8b059,0xf67003df20fb9c6f,0x1fb03df72b146f01,0x36413df0bd23df30,0xcf998b70463df07c,0x1fd33df2b4433e,0x3df99b03df0563df,0x36943df49348f794,0x46f03a153df2b44,0x3df7bc53df2b2b94,0x9653df2ba301f0d5,0x99293e29b6b6b92b,0x2dfa2e53df990e7b,0x98b22928b9927c85,0x914263df4046f022,0x1df994301f163df7,0xb0102301f563df55,0xf36f3df7b12b2b12,0x92b17c3df2b7ca01,0x96262212219b6b6b,0x2dfa2af3df690e7b,0x98b22628b9927c95,0xe3a3b363632a4b22,0x63b2e63b63300661,0x40c1b1ba267b201f,0xaa41fa1aa1aa4a6b,0xa1e0c0d5dfcca0e7,0xf0baf0a1dfaaeb2e,0x6df74396df40496d,0x11aa19ba5ba01f19,0xdf9a0e8aa2a22122,0x22a2aa2a8b992ad6,0x21df667c670b22aa,0x212219ba5ba2ecfc,0xdf6a0e8a6261aa12,0x90ea22628b992c47,0xdf7102012b22aa2a,0x44c31dfc31df3457,0xc21df0e62b2b0b0b,0xec31df577df648f,0x22952df7caac21df,0x1e29badcfc21df00,0x228b992a0e8a2611,0xdffcf0214046f0e0,0x9e52df62401fd52,0x8b5e027e028e066,0x9b669b1e24e08b3e,0x62df6162df5e22e,0x7b20362df230106,0x6262df21020062df,0x10162df07b203020,0x20b0b9220b922620,0xe282898b8b955a6f,0x82d2df885e29b891,0x8b92585858b9c0f2,0xe282289224b88289,0xb7bec0e94b9224b1,0x9554b4b881e97c97,0x6b12190eec9988ec,0x17b1210b162e10b1,0x294b4b990e211216,0x4bcb0e0834df502,0x50cb0e0cb505500a,0x58585cb889cb8cba,0x2e89cb998a0e87b8,0x5989cbcba94b8899,0xe1a0e1ab199aa588,0x922ab11219c6df20,0x11e290ea3e1214b9,0x14b992212133110b,0x21210b16b11e2aa1,0x920b17b120e131a3,0xbfb0e20e1aa214b9,0xb0bdb1cfbfb4c50,0xb68f90b0b4c0b4c,0x661c0b662dfcaf0b,0x8f4c0b0b4c0b000b,0xdf2ba0e0b660b0b5,0xb62b0c2b660ba503,0x2b0662b2b0c61e2,0xb60c2b001001020b,0x200a0c02ba02b002,0x60e0330e00b06040,0x66a0c0062b2b000c,0x79b0e766bb650500,0xb0b20020b760e7bb,0x7057500b0b660b7b,0x79b0e71cfbbbbb50,0x20b71c70e2df77bb,0xbbb0b0b4b2270e07,0xbd2ffbfb461df1e0,0x461df0b2620b20b4,0x1df0b0b660b40f0b,0xe0b4b0b0b220b46,0xb8b9b285050461df,0x9b0b9b0b202242f8,0xe82df0bf82df0b28,0xb4ba6f0b0e29b0e2,0xb9b0b8b0b4b0e280,0x1c2df20b27b0f8b8,0x272e20b7b2df9b0b,0xb77bbbb78b289b0e,0xd2df022bb0e7e0ff,0x22bb0b0b8771e279,0xd3d8834f0b80b877,0xb8861fa33df4b4b3,0xe3d4b664b4b883d4,0x9072df94b0b0b222,0xb24b77652ffc8b4b,0x779d2dfe2fc62df0,0x2dfd52df224b0b1c,0x720ae2df6fc78bf6,0x50500b4b97f2df00,0x4b0b0b980ffbfb3d,0xdf0b883d0b9b0b77,0x5000e29e2df0bbe2,0xf84b0b3d4b0b0b4b,0xb0b0b4b0b0b82234,0x20b2998b8b955224,0xb9b2996e20b0b1e,0xd62df2991e20b1e2,0xf950b958b0b0b20b,0x291f0df8b98b1f0d,0x8b71f9143df8b992,0x4b4d0b9b0b90b0b9,0xf0bf62df0bc0f34f,0x224b50b0b0e2c62d,0x9b1f0df9b1f0df4b,0xdf0b0b1f0df1f0df,0x62df924b24b9b1f0,0xb0be62dfeaf20b2b,0x85fd0b050b50daf0,0xbfbf2ffbfb361df8,0x61df0b9b0b200b20,0x82df4b0b0e20b0b3,0x1e0b361df0e0b88c,0xb80b372df0b361df,0xf573df68b8272df0,0x67d472df6672892d,0xbb92dff92df81ffb,0xf572df680b482df4,0x1c80e64c661c272d,0x64c6681c1c0a2df6,0xb0b4c4c1e6a72df,0xb1a2df80b88cbcb,0x8cb0b1e8660b0bcb,0xf40f4b22c2df98b8,0xdfedfbac8b0b582d,0xb682df78f4c725e2,0xdf372dfd72df80b0,0xa3df73f73f58ff63,0xf9a3dffbfb142df6,0xf182df73f73f88d4,0x8b72df0e2faf1d2d,0x2df672df0e73f998,0x2df660b0b1e73f87,0x72dff72df972dfc7,0xf72cafbb3df0b0b4,0xbb72df640f0bed2d,0xbfbcb3df0bfb0b0,0xb1cfbfb4c0b662df,0x2df0b4c0bbb0b0b4,0xb0b4c3e0b4b0b2ed,0xb1c0e0bb72df4c0,0xaf7ed2df20b98b0e,0xb152df0b0b40f0bf,0xbcb0b1e8cbcb0b0,0xb8cb0b0b880b080e,0xf4bfd2df268b3e80,0x62df0b0b1bff72d,0xf0beb000b20eb205,0xdf21c8fb050b382d,0xb050b508c021e2,0xb0b03ffbfba51df5,0xba51df0b9b0bfb8f,0xdf4b0b2ef2df20b0,0x1df50020b0b882e2,0xd72df0ba51df0ba5,0xe0b8572df0b80e0b,0x60b61e0b0e6fb662,0xb0e60bf4c0b64c0,0x4c0b68f0b98b0b8b,0xb9b0b0bdb1cfbfb,0xb0e2dfed2df0b4c,0xb4c20b0b20b0b1c,0x252df0b0bfaf4c0b,0x9b50500e0b1c0b0b,0x27b8b60b691f8b8b,0xb20b2e29b0b9b0b,0xb9b2000b02e2876,0x2782df0b29b29b0b,0xf20b260b6882df1e,0x9b60b68b61e2982d,0xf68b661e28b8b68b,0x29b0b9b0b27b2613,0x882df660b782df2e,0x29b669b2e211f1e2,0x9b505024bae29b1e,0xb0e29b2e2b3f8b8b,0xb80e24b9b4b9b4b4,0xb9b4b9b9b4b280b0,0xbcb50508824b0e24,0xcb2a2df89c72f7dc,0x4b228cb89b889ccb,0xdf88cb8cbcb880b8,0x54b508b9b24b8272,0x229b275f8b5fd4b0,0x9b4b4b2e2fc2df4b,0xb9b4b9b9b24b4b9b,0x824b2280b0b80e24,0xb25fd8058508b9b2,0x6e2df829b2c3f8b4,0x89b9b89b8c0f80e2,0xf8289b824b8a82df,0x8224b0e206f8092d,0x850cbcb88372df82,0xcbbc8e4fbc5fd805,0x9b888cce2df88ccb,0x824b28cb8cbcb8cb,0xf2e8d82df880b84b,0xb5050f4ffbfb261d,0xf0b2021e0b261df0,0xb0b0b261df0b261d,0x80b8d82df20b24b9,0xe08b8b2e00b0b0e,0xc660b1e29b0b9b0b,0x2020b9b1e0202001,0x21e0200b292df00e,0xb2e0fbfb2e050b00,0xb72278a1df0b9b0,0xa1df1e0200b00822,0xb00b392df00b0b8,0x7057500b2e00b66,0xb779b9b1e766bb65,0x70e0728760e7b1fb,0x6228866bbeb6bb22,0x9b65c2df2627668b,0x2df9b24b27229b22,0x67f8b8b9b4b8b259,0x20b0b229b4b24b27,0x29b9b22721c229b2,0xb0e76677bb624b9b,0xbbeb6bb79b22022b,0xbb78b4b4b774b722,0xb0e7f0f254df77bb,0x70b722770e2df77b,0xbbbbb77b9f79b227,0x77221c0e7bbebbb4,0x792dfeb4b472df4b,0xfe2df00720024b4b,0xdf3d3d50500e27eb,0x9b4b774b8ba1f754,0x80b0b8224b4b3d4b,0xe3d4b3d0f2df004b,0xdf4b4b592df224b1,0x5022692df0e4b792,0xe777f864dfbbbb50,0x2271c220e7bb79b0,0xbb4bbbbb7bb20028,0x67d4b4b871c7bbeb,0xe68cb6297c2dfa5f,0xcb1e60864b6cb681,0xcb656568868cbcb6,0x64b226cb69b680e6,0xe6cbcb6cb8609c0e,0x620eb229c060e80,0x2bf4b8c20024beb0,0x6cb2e6cb660609c8,0xb29c680e64b696cb,0x50500e80e6cbcb6c,0xe87d87f784dfcbcb,0xe80b84b228cb89b1,0x80ecbce2dfde2df0,0x88a92df4b4b8cbcb,0x8686cb69c88572df,0x8868cb0b6cb66066,0xb69b620e68b65050,0x69b2002870b63e29,0xe024b0b624b229b2,0x1e29b69b60e068b2,0x20269b1e0860b600,0x62e0607d2e020e02,0x260072272d0df69b,0x9c62d0df062e082,0xf2e09c1e060b69c0,0xdf4e03c4df02d0d,0xb224b2d0df9b9b2d,0x2d0df016f8258004,0x2df00dafd92df00e,0x9c0e016f0b0b0c9,0x6af8bc5858cbcb88,0xe8088ccbcb1c1c5,0x4b28cb8cbcb8cb9b,0xbb0e81c880b84b82,0xaf7cccb5df75d7bb,0x5f3b5df7481df77,0xbebbb8bb79b79b77,0x76a2df7ba2df0e7b,0xdfeb77fa2dfeb778,0xeb0e78779a2df7a2,0x888a2dfeb8672df8,0x5df5dbbbb832dfcc,0xc5df5dcc79b9b7c9,0xe78cc5d85d33fcc6,0x2dfbb4a2df79b9b1,0xa2dfeb8cb9b8bb49,0x79b7eb932df4dbb5,0xdf8eb7eb7874b79b,0xb8872df78f26faa2,0xa2df8ebbafda2dfe,0xfba82dfeb80b2dfe,0x8b8b9202052504b6,0xb0e29b29b27b70e9,0x7e2df822a8f0b224,0x2df0e299b29b9002,0xe5dfac8b0e292259,0x2df4c40f27268af9,0x872b2df4b2df776a,0xc501c051c503b2df,0xc9b9b1c771c1c4c4,0x770e2df71c221c74,0x1c73e4c200220b62,0x5e2df06f88f881c7,0xb920500b20b8f2df,0x9b29b2878998b928,0x82ec2df2ee2df0e2,0x99b24b6e2df92c0f,0xe06270e2980e24b2,0xb29b22e08b1e08b2,0x2dc2df21f2df2009,0xb229b02c0f822552,0x2692df28b2df09b9,0xf0b22bb2dfab2df2,0xc92df1e098f022ea,0xbe27e08b008b7e02,0x209b0b0b2e9b22e0,0x2bf0b0bdb2df1e0,0x6df00a31df6e026e,0xb2df29b29b2ce023,0x20c2df0b29b2df2f,0xf098f0bb2dfab2df,0x1df9ba31df9ba31d,0xe0a31df09b0b0ba3,0xa92df0b0beb2df1,0x8b57578b9b27022e,0x29b2e3f8b72582f7,0xb79b722c0f80e207,0x79b82777a2df79b9,0xe22b2df73c2df72,0xb5050972df827227,0x9b877e9f976dfcbc,0x827726627227cb8,0x6c2df2ecb4b2280e,0x78b9b27881c8774b,0x9b724b0729b258b5,0xb70e279b9b2779b,0x5750bbbb27224b7,0xb9b79b0e71c1c507,0xbb80ebb771b2df7b,0xe072871c0e7bbeb,0xb86df6fb8871c227,0x8b050b9f2df7c2df,0xf0072002052201c7,0x8b0bbbb0e279c2d,0xbeb0ebb77bb9b1e7,0x1c1e24b74b72277b,0x54b503d3d4b4b27,0x4b8bf9f986df504b,0x2e3d4b4b3d9b4b77,0x4b4b80b0b8224b4b,0x28c2dfac2df4b0e0,0xb2df0e4b24bcc2df,0xe9b270e68b8b6228,0x2df21c229b229b60,0x2e2721c6c2df1c5c,0x675050bbbb2cc2df,0x7bb9b0e7c5f096df,0x7276277bbeb0ebb7,0x4b7eb87762002822,0xb508b9b4b4ba72df,0x88b1c0e8b501c058,0x2e29b29b9b22e9b2,0xe200280b670e21c,0xbcb2ec2df880e21c,0xf3a6df884b31f88c,0xb4baa2df8cb1e80a,0x68262824b82ecb8c,0xb4b8d2df28820e86,0x87d2df9840f810f4,0xd21dfac8b6fd6df8,0xdf4f2df1c77ba2df,0xfb3bf40f287273c2,0xf2df2c2df26f51f6,0xb056d2df40f720ba,0x720da2df9bac78,0x5392df89274c2df,0xe0b22002ea2df9b,0x6df78b0bbbb28227,0x5faa6df72c70700e,0xf7bbe21df79b2e7e,0x7bbebbb8bb77fa2d,0x2e24b2df74f2df0e,0xdf8eb727827ad2df,0x50cbcb22c0f98c72,0xfba6df4bfb508058,0x70f89b877898b843,0x9b8cb4b80b2df8cb,0x5f2df80b8cbcb8cb,0x824bbd2df2e288f8,0xf8ab2df4b234f84b,0x58b9228d72df6d2d,0xeeb2898b92595eb,0x2891e20b99b29922,0x92e291e22c22eb3e,0x8b7cf98293d2df29,0x5a96df58b87cf8b9,0xb92c922c295838f9,0x99888bc7f9ca6df8,0x4b88a2dfcb7cf9b8,0xf9b7cf4b7cf227cf,0xb7cf997cf7cf9b7c,0xdf83bf8a6f34f4b9,0x4bcd2df24b0e23b2,0xf2920d2df92792df,0xd92df994d2dfbb2d,0xb2f3f8b9af8b8b9b,0x9b9b9a2df0e9b278,0xb2df1c1c9b29b9b2,0xd2df272ad2df0e26,0x782df0b0e2f72df8,0xd2df2bd2df222c22,0xb204f8b888b9b22c,0x229b224b0b0e8274,0x28274b2281c2df28,0xa0ffb75050bbbb0e,0xbb9b0e71af4e6df7,0x7bbebbb4b7bbbb77,0x72002270b21c220e,0xb74b70b71c7fd2df,0xc01dfa0f4b4b0b7e,0xffb7c01dffbbbbb,0xafa0fae6dffb1c7a,0xbb1e74b0b0b4bfb2,0x1df4bbb4cbb1c7bb,0xf0b4bc01df0b0bc0,0x70bc01df4dbbc01d,0xb74b70b71c7fd2df,0xdf0b4b0b0b4b0b7e,0xb2e2df0e0b1c1e2,0xbf2df26fbc82df0b,0x5750bbbb0bf760b,0xc12df9f6df7fb507,0x7bbebbb77bb9b0e7,0x70e072270b227627,0xb0bf4b0b770b7622,0x970e08b3e08b04b4,0x1e01e297670e0279,0xe08b3e08b020e027,0xb71e20e027279970,0xb020e027271e0870,0x9970e08b3e057008,0x870b71e20e02277,0x200221e02772022e,0x70e08b5e057008b0,0x297670e027227799,0x27272727022e01e,0x9003d020022c022e,0x994b2e0df6df5e05,0x94b0e03d4b994b4b,0x94b02e25c0f8994b,0xb90b0d2df4b994b,0xdf98f021e09b62df,0xe02c002c3e0203e2,0xba01df79977e02c2,0x4b0b0b4b9ba01df9,0x220b797971e02c0,0x2c04b0b0b4b2c2e,0xdf00a01df2e02c6e,0x4bce0007df2e0ef6,0xa01df3da01df4b99,0xa01df04b0b0b4b3d,0xd2df4b94b94b1e0,0xb4b098f092c0b0b,0x2c2e04e2df04b0b,0xb28e7f8b50508b9b,0xe29b29b889b9b824,0xe080e21c667224b2,0x227e2df281c80e20,0xdf8d2df21c3af68b,0x2df8c882df829892,0xff92df14ffb6fb16,0xdf8e2df60b0bcf2d,0xf8eb008204b05d82,0x528c01e80bc292d,0xf4b051c0b201c8bc,0xbcb8c89c2002db2d,0x1c8080d17df8bc0c,0xb8cbcb8cbcb2e81c,0xe81c84b884b980ec,0x850cbcb2e81c28c0,0x8bc15f417df50805,0xecb8cbcb8cb9b1e,0x8eb2df4b4b824b28,0xf2a2df3a2df0e80b,0xe61c4c68c1e88e2d,0xb64b4c4c64c61c81,0x661c1c0a2df61c60,0xb0b0bcb0b2e8cbcb,0xb0e81a2df0b866c,0x501c051c504c4c88,0x1c774af1ce1f1c1c,0x27272e4c1c9b4c9b,0xf0b0b200262281e7,0xe82df9e2df1cae2d,0x8b504b054b508b9b,0xb9b4b9b9b4b27b1c,0x4b2670b87e29b29,0xfb024b0b0b0e20e,0x9b0b0e0fb1e050b0,0x2d2df272700b0b4c,0xe0881e020b62000b,0x8b1e05eb008b00b0,0x29b9beb9b9beb0e0,0x2e080b0b80e04e20,0x51c004c02021e02,0xc9b4c9b1c2e01c2e,0xf3d2df272704c4c1,0x2e062280e08cd62d,0x8c01c1e00b0b01c,0x2e05b27df00901df,0xf9b901df4e0c27df,0x4b00e901df9b901d,0xdfe62df4d2df24b2,0x82581e04e2df03e2,0x8c16f1e00b0b016f,0xb668d1df4e06fb00,0x62006800272700b9,0xe6d31df60b2e020b,0x31df775050f22df1,0xd31df9b66d31df6d,0x9d2df2720e7d31df,0xdcf60b0e6777b2df,0xf200602266226286,0x7dfcbcbf82dfbe2d,0x8cbcb775050f7f13,0x7727270ecb88cb9b,0x280e082776620b28,0x5050668b668b6882,0xe29b29b669b69b26,0xe2df200270b68685,0x585008f8b8b9b2e,0x89b9b828868b6508,0xb685e29b289b9b8,0xe20e080e261bf687,0x8b9b61e23f2df281,0x18f68b661e28b8b6,0x2e2828c9f68b8b66,0xb1e289b9b89b669b,0x2df3e261bf68ae29,0x65066d21df60e22f,0x9b66d21df7750605,0x2720e7d21dfd21df,0x220b66220e68677,0xb8b9092df5f2df20,0x9b9b27b799502098,0x2e2cc2df299b9b22,0x4b2922cd2dfbd2df,0x82df0b223f2df822,0xe200206f2df9229,0xb88cb9b84e07dcb0,0x1c8626227270cbc,0x8b008b081e02084e,0xb889b9b83e0580e0,0xdf861c68003e2029,0xcb021e02024e0382,0x8cb9b85e0580e0bc,0xb284b827270cbcb8,0xb081e02084e06620,0x1df0b4b1df4e0fbf,0xb272700b9b0b0b4b,0x3e00b062620b1c00,0xffbfb3d200b1e00b,0xb4b0b4b7750505a,0xb70b70b73d0b4b0b,0xb28660b2720e2df0,0x8b9b20020b0b7720,0x9b27b5050922df8b,0x3e29b29b0b0b9b0b,0x8f20b226761c0b1c,0x2dffbfb3d2000e2a,0x4b0b0b4b775050c2,0x620b4b2720e73d0b,0xb0e00b20b0b7762,0x7502090b98b8b922,0xe2820b9b4b224b7b,0xa6f20b4b224b20b1,0xf600eb200b200522,0xb0be22dffbfba81d,0xfa81df0bfb85050f,0xba81df9b0b0ba81d,0xb20b24b0b6d2df0,0xe0b0e80b88e2df0b,0x3e0191df2e020053,0xdf4b994bae0237df,0xdf08cbcb8cb66191,0x84b989664b1e0191,0x26e06482df681e0,0xb1e2ae08b5e08b2e,0xe21e02089b9b81e9,0x8582df8f2df83e07,0xfe06a1df2e026e0,0xb4b9b4c9b1c72270,0x271e06a1df04b3d9,0x9f2df4b1e0272727,0xf2e0192df6e04b1c,0x7ce0337df5e0e21d,0xbe21df9be21df722,0x1e0e21df08cb9b89,0xf2df83e027272727,0xdf2e026e08682dfa,0x4bce0437df3e04a1,0xbcb8cb4ccb1c4b99,0x4b94b1e04a1df08c,0x8072df4b97d2df89,0x26e081ccf2df81e0,0x8b91e28b8b98b9b9,0xb0b0b98b032df98b,0xb0b0b2e9b2e27b28,0xf0b0b1cee29b1e29,0x10e2ef2df3e2b92d,0xb7c0e1ab12f3df2b,0xb0e2b0b0e12bab2,0xb10b0b7c4b4babab,0x2b0e12b60e1ab122,0xb160b664b6ab0b2b,0x613f3df11ab16b12,0xb2e12b6161210b1,0xb7055060b664b6ab,0x4b7075df60e7bb73,0xb6b8f6677bb65005,0x36dfa166a7bbbb6b,0xab0b4420e161ab1c,0x60b664b6]) Qo QH QJ rfl (by decide+kernel)
def RZ:=[0xf000c000f000c::Iq,0xf0f0f00000000::MR,0xfffff00000000::Iz,0xc000c000cc00cc::IK,E1::Kb,Gg::P1,Gi::Jc,P::PB,P::E4::Io,P::O::IK,P::O::LT,P::O::IP,P::O::A::NI,[P,O,A,E,Ap,C,D,G],[P,O,A,E,AB,D,G],P::O::Ku,P::O::A::PC,P::O::A::My,P::O::A::KV,P::O::A::KK,P::O::Ot,P::O::A::KJ,P::Ad::Ku,P::Lq,P::Ag::IK,P::Ag::K1,P::Ai::A::KK,P::Ai::IN,P::Ak::IK,[P,Ak,A,E,U,C,D,G],P::Ak::PQ,P::P4,P::Ay::PP,P::H::DP::Io,P::H::NJ,P::H::Ax::Ix,P::H::Mt,P::Ls,P::H::Jh,P::KC,P::H::Mc,P::PF,P::H::M7,P::H::J9,[P,H,A,E,AX,C,F,D],P::LK,P::H::LB,P::H::JU,P::Lg,[P,H,A,E,C,F,BP,D],P::H::Iz,[P,H,A,E,C,F,D,B8],P::H::Jw,P::LY,P::H::Kh,P::P5,P::H::Pp,[P,H,A,E,C,AY,D],P::H::A::L5,P::Mi,P::P6,P::Fh::M7,P::Fh::Io,P::Ax::A::Iy,P::CP::IW,P::Ac::PQ,P::KL,P::Ae::A::Jf,P::A::Ey::IC,P::A::CI::Iu,P::P7,P::M1,P::A::Aw::Jf,P::N8,P::P8,P::A::Np,P::A::E::EG::Ip,P::A::E::AB::Jf,P::A::E::AB::JA,P::A::Lk,P::A::E::Dx::Jg,P::Lh,P::A::E::AG::Jf,P::A::E::NG,P::Oa,P::M0,[P,A,E,C,Aa,D,K,G],P::A::Kc,P::A::KD,P::A::MM,P::N9,P::Ld,P::PY,[P,A,E,C,F,FW,D,G],P::IU,P::Jw,[P,A,E,C,F,D,Il,G],[P,A,E,C,F,D,0xfffff0fcfffff0fc,G],P::P9,P::A::K9,[P,A,E,C,BP,K,G],P::Kb,[P,A,E,C,BH,D,G],P::A::PD,[P,A,E,C,D,AI,G],[P,A,E,C,B8,K,G],[P,A,E,C,Al,K,G],P::A::Mv,P::A::E::OI,P::A::E::PS,P::Ju,P::A::Qa,P::A::Bi::Ip,Bz::Iq,Bz::IN,E2::Jc,Cm::IK,PB,Eg::Iq,Eh::KC,Eh::IK,O::Gm::Iq,O::Ei::Io,O::DL::Io,[O,Ad,A,E,Ap,C,D,G],O::Ad::A::PC,O::Lq,O::Ad::A::KJ,O::Ag::NH,O::Ag::IK,O::Ag::Ji,O::Ag::A::Mp,O::Ag::K1,O::BB::A::KV,O::BB::IN,O::Ej::Io,O::Dq::IN,O::R::IP,O::R::Le,O::Ab::N2,O::Ab::Ac::IN,[O,Ab,A,E,C,D4,D,G],[O,Ab,A,E,C,D,BI,G],O::Ab::A::KV,O::Ab::PP,O::Ab::A::E::Nn,O::Ab::Le,[O,Ab,A,E,S,D,G],O::Ab::A::Ap::IZ,O::Ak::Ji,O::Bk::Iq,O::P4,O::Ay::Kp,O::Ls,O::H::IT,[O,H,A,Bh,E,C,F,D],O::H::M5,O::LY,O::P5,O::A0::Kp,O::J::I::Iu,O::KH,O::KZ,O::Ac::Ji,O::Ac::IP,O::Qb,O::Ae::Iq,O::KL,O::Fp::Io,O::Aj::Ji,O::Aj::PG,O::Aj::IF,O::Av::IT,O::K7,O::A::Bm::Iu,O::A::I::NI,O::A::I::Bh::Jg,[O,A,I,E,Ap,C,D,G],O::A::I::PC,[O,A,I,E,C,CW,D,G],O::A::I::My,O::A::I::PD,[O,A,I,E,C,D,W,G],O::A::I::KV,O::A::I::KK,O::M8,O::A::I::MT,O::A::I::KJ,O::LW,O::OA,O::OB,O::A::Ah::IL,O::A::Bd::Iu,O::Kr,O::N8,O::A::E::PU,O::A::E::Qa,O::MD,[O,A,E,C,D2,F,D,G],O::Oa,O::M0,O::IV,O::Ku,O::A::Kc,O::A::KD,O::A::E::Mq,O::Jx,[O,A,E,C,AK,D,G],O::Qc,[O,A,E,C,Df,D,Al,G],[O,A,E,C,Df,D,G],O::N9,O::A::E::OJ,[O,A,E,C,F,AR,D,Al],[O,A,E,C,F,0xffcfccccffcfcccc,D,G],O::Qd,O::LG,O::Jw,O::OL,O::A::KM,[O,A,E,C,F,D,CL,G],O::A::E::PX,O::A::E::MB,O::A::J8,O::JI,O::OM,O::P9,O::Kb,[O,A,E,C,S,D,Al,G],O::MY,O::A::E::Mz,O::A::E::Kv,O::A::Ap::IL,O::A::Ap::PX,Gk::Iq,0xf030f000f030f0::Kd,0xf0fff000f0fff0::Iq,C3::A::KD,C3::Iq,Gr::Iq,CC::Qc,CC::Iq,Ad::R::IN,Ad::NH,Ad::H::JU,[Ad,H,A,E,C,Y,D],Ad::IK,Pw,Ad::PJ,Ad::A::At::Iu,Ad::A::At::IB,Ad::A::At::JJ,Ad::Ji,Ad::Qe,Ad::LW,Ad::JT]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ug:LevelN true Ql 7 RZ:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 5786 [0xb62b42244d2b1b2b,0x64d0b055020022b2,0x5e50c660b662b6fb,0x1e568a66a0c5a66a,0x660c650055aa060,0x62a0c0ba66a68505,0xb72002aa6a1e6a62,0x370e57377bb73b7d,0xdb1e7bbbb5005973,0x2b990ebb4bbbbbfc,0xb0e22b1371df2b6b,0x12b2b8c2b7f6df12,0xf92b0e52b2b22b0b,0x1df0b2b371df077d,0xdf2e2bafb371df37,0xb0b803dffb2b703,0x3dffc72b14046f3,0x93f7905567df3239,0x279b79b7055021a0,0x9b2000e2763df767,0x79b20b4b22fc8b8b,0x2c03df20b0b4b0e2,0x83283df373d3df32,0xdf7cc8f4ba7a23df,0x3dfaaadad7b65d3,0xb7cad7c0e4b7c66d,0xbadad994b4b7c7b7,0xead7cd2fe03df4b4,0xa0e15b0e1c1f2b10,0xb0e12b5b2b0b0e1,0xa81e180e5b110e2b,0xab0e12f3df2b10b8,0xe12bab2b117c2e1,0x4b4babab0b0e2b0b,0x2b97b12aa20b0b7c,0x12bab2b7c0e1ab11,0x4babab0b0e2b0b0e,0x4b17c1a60b0b7c4b,0x3df2b2b1aa2d03df,0x2b62ba2bad0e2b9f,0xb2b4b0e2b92bad0e,0xc4bad0bfbad2b0b4,0x921223b3df20b0b7,0x1ab12bd2f4bc43df,0xb0e12bab2b617c1e,0xb0b4babab0b0e2b0,0xba2bad2b22b22b20,0xb90e2b1e12b2b7c2,0xf0b0b7cfbfbadad0,0x121013df117c1153,0x17c161c1f116b16b,0x2e126b2b617b1212,0x522c8f7b0e6b0e2,0xdf50504df604df50,0xf42f97b23dffcf23,0x9e04df0d04df014d,0x2ccffb19006042f1,0x63f2b661df2b20e0,0x61df2b1e02b2b62b,0xb0e2b0b112b222b6,0xffbfb661df661df0,0x7c4df5fb0e0b113d,0x3df7c23dffc73657,0x13df4bf513df4b22,0x3df8c43df1453df3,0xb20b4bf7c613df93,0xe2553df229b1e20,0xb9b043df90e20b29,0xdf8b0b7c20b8b9b0,0x3df1264b75df4313,0x77daf997c129c71,0x7b77e23dfdb8c4df,0x7b734e4df5e4df4b,0x91e7405df7b74b7b,0x77bbb7b9977bb97b,0x4b98bbbbb7b97c7b,0x4dfa4bcb4b505df8,0x7cbcb8b4b87baa9e,0xecba77b0f033df7,0xf4df7f4df2ce05df,0xf133dffc233df056,0x5dfa7077bb794bf8,0x1e7bbbb2c780e7b2,0xba77e0f433df86bf,0x8d8fa877870ebb8b,0x33df7dbd35dfac70,0x60e4b88ec4b7b7b8,0xb59fecec4b6f35df,0x4b61fb33df8859f4,0xe4b7b7b0eec7cec,0xf7c4b9623df94b7c,0xf64b9988ec4b004b,0xbfcecfc004b6345d,0x2eec4bfcc33df884,0x723df94b7c4b7b7b,0x7b4b77a45df364b9,0xb73b7e1f7db77c4b,0xb7075dfa45df0e7b,0xbbbb45df7c45df74,0xfe33df4be13df77b,0xa0e70ebb4bbbbb52,0x7155df34be8f7c4b,0xb523df35f3f45df3,0x50db055df50057c4,0x4b3a45df77a9935f,0x4ba36ac8f4bd03df,0xdbe65df0dbc8f4b,0xc813df76bf4b077b,0xdf750b45dff65df2,0x23df9f8f8bffc643,0x5df7c4ba73763363,0x9843df507c45df17,0xdb275df0dbdb097b,0xfd43df265df00750,0x5df375df99fcc33d,0xb9a43df365df05d4,0x3df465df007367b7,0x5df113df4b9fc7b4,0x80f500550e45df47,0x9713df36f5bf7d8f,0xdfbb0df0fce23df0,0xdf6823dfac6bfbb0,0xe0fc7b0e13df6575,0xbfc833dfbb0dffc1,0xebb0dffcd43df1e4,0xb913df7b7bd13df3,0x77bb907b2e7997c4,0x98b7b4bbbbb0e97b,0x9d8f0e97b7b4b7b7,0x5323df95e8f923df,0xb9231df955f8f7b5,0xe231df9971f1e94,0xf997b7b1e9231df9,0x71e9123df97c313d,0xf77bb7bb7678c4df,0xf74b73a45df7b25d,0x77bbbbf65df7175d,0xbe2f253df4b823df,0x4b4b0e70ebb4bbbb,0x5504b923df013df,0xe236632a9b0b3b0b,0xb9b22778b9b2000,0x736220b7c0e2a9b2,0x73b707db07c94b0e,0x5df00797376377bb,0x43df4bfc77bbbbc7,0xe70ebb4bbbbbfc7,0xf5dfd36df997c4ba,0x6df21b0f7df5df4e,0x22b14421e166b184,0x56df212212aa0e6b,0x1127bf12ab220e1c,0x4b90bab733df90e2,0x16b16b12194b2121,0xe1f26df1336df,0x6b22b14124017b02,0x2b222b1125bf7b0e,0x2b9b920e15e22b22,0xaf90e21198b298b9,0x86df34496df32b9e,0x21e6b3e1fc72b13f,0xe17c7b221e10e6b,0x44d6df0227c887b2,0xf72b1533dffc6df,0x121e1fb6df115b1e,0x5b2b0e5b112c2b0e,0xba0b533df1120e18,0x134f80b8811d8f82,0xbab90b2c2b0e124e,0x3df0b91120e14b92,0xdf90e0b1194b2b63,0x70550276b76b7b62,0xe6b2000e2307df76,0x4b22fc7b0e276b21,0x76b722733df20b0b,0xe23763077b0276b,0x770e276b21e6b200,0xb96227c4b227b7b,0x17df34827df061f8,0x7df122bfc712b139,0xbf33df94b27c2912,0x33df446c62dfe8f2,0xd23dff43df52f2bf,0x14babab0bab0b3e1,0xb7c4b1e0b2b0b1e,0xc7121a34537df30b,0xb21633df8c36f2bf,0x3dfaae62df92b994,0x222ead7cad7c7c34,0xc991e7c0e17c2b2b,0xc1df123df97c7c97,0xb9b0b9b0bd62dfd,0xe205501c660b2,0xe20b9b20b9b8b9b2,0xb220b933dffc8b0,0xdffb4cfb22043df2,0x58b1c66fb8bfb761,0x8b761df50050e8b5,0x8b761df8bfb761df,0x33df8bfc0e8bfb8b,0x3df8bfb771e8bfba,0x737dffb6df8b8b14,0xdf29923df2b353df,0x4227df6f62df2243,0x62cfc72b1727df06,0x2b1047df463327df,0xa3f82b90067bffc7,0x2b62b22b9b2b9b2b,0xb2002055022027df,0xb0e22b9b28b9b2b4,0x2b3b2b1e2fc8b2b4,0x2b477df62b382bec,0x2b02bdb02b2b332b,0xec0bfbfc2b4b0b00,0xb2b772b4b2b92b2b,0xf210fc6df0e0b2b4,0x3427df62cfc7e43d,0x7053df2b1567df40,0x6f0df3b3b6f0dffc,0xf6577df6153df3aa,0xbdb050059933d33d,0x6f0dffc1e6f0df0d,0x3df943df7c7ca99a,0xffc35ffcfc997741,0x3df5d0df3c3c5d0d,0x37df253dfdbc2f43,0xdbe33dfb8f677df6,0xe0843df599527df,0x67df00a03df558bf,0xf99433df3e5d0df4,0xdf133dfa43df033d,0x3dfb43dfe03dfb33,0x67df0fcfc1e97751,0xffc7219567df0043,0x27df777df219567d,0xf11533df667df06,0x554e22b622b9b2b8,0xe22b8b9b9b22b9b,0x8b0e211223df8b11,0xb2babab2912120e1,0xf4b2053df20e14ba,0x1c03df90e211323d,0x1737df12c116b16b,0x7b151212121127df,0xb7c20e10e6b22b6b,0x2b2b3b2211f8f7b2,0x9b8b2b2233220e32,0x7c0e22b8b9b9b22b,0x1523df8b2f43df2b,0xb90b220b0b90b221,0xb9fb1190b22fb990,0xb95bab5e11e0b2b2,0xdf997c3e14b99ab5,0xb8991194b2b7c613,0x120e199072df9984,0xb0e14b92bab90b2b,0x20e190b1194b0b92,0x99ab2eb1221f67df,0x1194beb22121214b,0xb5bab5bab05fe129,0xb88ab95bab95baba,0x9613df997c9e15b4,0x984b89623df984b8,0x353df9533df132df,0xf529e43df99f33df,0x256f992b1df92b1d,0x19956f0e97c22992,0x434d6df71f1e9191,0x16b1e2f2b353df0e,0x20e131977df3216b,0x2410e6b27b17b121,0x222b1a23df7b2b14,0x21e1e77df2c216b1,0x23df7b2b1440e6b2,0xe2662c20b6b6b22b,0xdf12210e6b26b6b1,0xf20bc23df7b0b453,0x46b2b1b2b1e2553d,0x422344342b0e02,0x6b26b2b2b6b05504,0xb7c1e2a53df2b20e,0x2853df7b753df2b2,0x6b2b222b7b2b7b1e,0xdf2ba53df2e26b2b,0x2b7b2b1e27c2bb53,0xb26b1e21e6b1e27b,0x2953df2e7bde23e6,0x53df4567df00434e,0xb73b7078b0c4f79f,0x77b033778b673558,0xb1e578bbbbb50050,0x7a7bb5bb4bbbbb78,0xdf1b1b5f0df1e58,0x3df209344340045f,0xdf0550400402265,0x551df97c7caa3e5f,0x2df551df0e9463df,0x6342246b2b1b2b17,0xb6b05502000e232b,0xb2bb63df220e6b22,0xdb4b8701e2a63df7,0xcb0df07db07b7bdb,0x4b37007cb0df3b3b,0x50057b7b339bf686,0xfdbdb7b7bcb0dffc,0xb7b3ecb0dffcd63d,0xb3df4b12099dbdb7,0x9b0b000b0e50b039,0xfeb0b0e20b0b4c0b,0x4c2002661c0bab3d,0xc0b0b4c0b81cfbfb,0x1e0b660b0be63df4,0xb0b0b4c0b4c0b0fb,0xb3dfbb3df0b0b8b8,0xc50b0b50b0b1c0bc,0xb0b4c0b81cfbfb4,0xe0b1c0e0bf63df4c,0xa2b97b10f3df22b0,0xb0e1a67b11f3df21,0x12b0e22b1ad2b6b2,0xb2b22b0b2112f3df,0xb9f3df62b2b7b7b2,0xb1162b12b2b1ad2,0x2b0b0b7cfbfbadad,0xf0f3df2bad2b6b0e,0x2b22b0b27c2b2f3d,0x4df92b2b7b7b2b,0xb2b2b7c2ba2bad2b,0x60b0b7cfbfbadad0,0x272dfabf683704df,0xdb50304df8b85003,0x2a63ff2f3383dfed,0x3df173dfaa3df8a1,0x12372df0b273df37,0x8ca04df203105eb0,0x2b10020f2fabf305,0x222bc51df2b2b0e0,0x1c51df0e2b00112b,0xfc51df0b2b2b62b1,0xb0b473dffbfbc51d,0x15ba5ba00a0e5800,0x885b2002163e121a,0x1e160e10e5b10b8a,0xe1680e1ab64df1a,0x5b1e160e13a3df5b,0xa074df1a6866865b,0xb10ea454df0e1aab,0xb1eaba110b1a0e1a,0x472df4baa4ba3e14,0x39c4df830b2174df,0x60e3c74df4b33b38,0xb3b3b333b88db7d3,0xf0e3b881f773df8d,0x12a3df3384df085d,0x6485df668385df68,0xb3df14a3df685df,0x30b673df161785df,0x33b3885df83572df,0xb3832b0e3d84df4b,0xf0b0b3b0b3b3b330,0x81abf2be84dfa85d,0x5b5b1e310e31381f,0x133b3b85df136886,0x33d84df4b1e30b13,0x2c85df0b0b0e3b0b,0xf973df8a3df80b1a,0x1df2b107beb2d85d,0xc4df6c4df495dfcc,0x2ba73dffb2b30dc2,0x1e2bb81df2b5b4df,0x1df0b33002b2b0e0,0xb60b0b6fbb81dfb8,0x3f4df7b53805df34,0xf3483dfb93dfeddb,0xca0e8c73dfa083d,0xa988aa325df7b0ea,0xd4fba3df88aa0c0c,0xca0c0cb73dfa0caa,0xe73df1ea667ca0e0,0xddb7953934bc73df,0x4b3634b7b8e73dfe,0x3535df7b4b7c4b3,0x73dfa1b3dff55df0,0x3f500350635df984,0x73df3d73dff73df0,0x85df1335b35b313a,0x8330b30b3131133b,0xe5b1e3885df8338,0x7b5df1a1a5ba0b88,0xb115ba8a5b5df1e1,0x93df11a1a0e181e5,0x3dfa83df11793df3,0x3df8118b0df811b8,0x2df8a8883df11ac8,0xd5df1a45b1b1ba67,0xafc5dfa1a114411b,0xb1ec5df8a0e788eb,0x811a4e180e5b15b5,0x181173df1693df1a,0x83df10ca5ba78f88,0xe1d83df1a893dfe,0xdf8a093dfa293dfa,0xb1193df8b0df88b0,0xf583dfa0c5ba1ab5,0xb32dfa32df5b683d,0x8b0df88783dfcb5b,0x493df1a1f83df15b,0x93dfa4b181983df1,0xf88b0df8a973dfa5,0xf88b0dfb73df8b0d,0xf872df8b0df88b0d,0xa3df83b3df2af36d,0x46df0b0b1983df7,0x306df0bb01df0e0b,0x3df0bb01df2e0b11,0xf0b0b110bda3dffa,0xb01df0b883dfb01d,0xfb0ba93dffbb01df,0xb0bc73dffb993df,0x7bb16df223346df3,0xf3c93dfed812b0b0,0x12b07b122123446d,0x6dff16df2b2d93df,0xdf2b6b2b222b2b54,0x2b020022b2b11061,0x93df2b002b2b7b7b,0xf061df0b2b061dfd,0xb1673df2b1fb061d,0xe50b00b0bd73dff,0x10b4ab1b1b0b000b,0xbab2002161144112,0x1ab0b0b10b8ed4b4,0x56df2ad56df1160e,0xa83df5a3df80b1a1,0xf80b1f93df11a3df,0xa1a5baa946df972d,0x1a3df5b5ba81e121,0xf15b110a3df80b11,0x1e1a1185b5b1b83d,0xa2a0b2a81ae93df8,0x11441121a45b1b1b,0x5b856df8a0e5881a,0x5b5b10b810ba0b5b,0x5baa881a811a0e18,0xe1a66df1ad66df1a,0x2df88a881885ba91,0xe5b1c83df15b1114,0x93dff93df1e16110,0xa0e780993df11ae,0x276df1a45b1b1ba0,0x85beb00a16114411,0xe10e5b1ed8188a0e,0x17c273df0e161fb0,0xeab1ab17c4b0e17c,0x114a3df1616114b1,0xaabaa72df4b7c4b6,0xb96df1121a8e6df1,0xab1d83df1ab110ea,0xa0b11a2e1a114b1e,0xb10bab0bb72df4ba,0xe11e0b1e19b6df10,0xdf3e14babab0bab0,0xe73df4b110b11ea3,0x83df97b1214b0e0b,0x217cf83df122b2be,0xe63df80b1093dfa9,0xe8aaab6df90ea0ca,0xe0c193dfa0c0ea91,0xa80b0b3ea662b2b3,0xfab96df958fca3df,0x258f80b1293df956,0xf11a3df393dfa9a9,0xdf8c72df80b1a93d,0x20b0b493df0e2142,0x93df1593df7b6dfa,0x3df982a2912d4f8c,0xd72dfad93df10b69,0x91e1bb6df1a1a5ba,0x5b1793df15b11a8a,0xa111a3df11a1181e,0xa242df8a8a93df11,0xaa2a921e1aa0ca6b,0xcaaab6df9aa7b7b,0xea2b2b3e0c893dfa,0xfafac1dfaa0b0b14,0x3e0c2ea92e1aa0ca,0xdf0b0baa111ea7ca,0x1a5ba5baf72df2a1,0xe5882a0b23e121a1,0x1181e5b1ed6df8a0,0xb4f6df90b8a80e16,0xee6df7eb31f6df3e,0x7eb31f6df324b2b1,0xaa0e1a1a2b1fe6df,0xe16114b1eab1ab1,0x1b2b0bf4baa0b116,0x411877df12b4ab2b,0xe72b0200212b114,0x14babab0b2b1002b,0x2b1f73df4b112b4e,0xf6b6b0b4b0e0b12b,0x6df70b0e20b7691d,0x4b0b000b0e50b07e,0xb691dffbed200266,0xb0b7a3df691df0b0,0xa10e0b660b0b8edf,0x1df0ea2e18e6df1a,0x2b1a12e0ca0c0cf9,0xf91df1ea160b0baa,0x2b95eb02312182df,0x10b95eb323eb22b1,0x9b0b183df071422b,0xfeb0b0e20b0b4c0b,0xb0e50b01c0b9e6d,0xb4cfb4c20026600,0xb1cfb0b8a3df4c0b,0xfb4cfb0e0b80b660,0xe6dffb0e8bfbfb4c,0xdffbfb1cfbae6df4,0xb4cfb4c500566b17,0xa3df573df1c4cfbf,0x80efb66fbfb1cfb9,0xb1a6714977df0efb,0x17c7c32b283df4b2,0x6adad6adab667c2e,0xdf2650f1e63e150f,0x383dffb2b658cbe6,0xdf658cce6df2ed83,0x2ed812b483df6da3,0x15ba5ba2b1a67b11,0x1e862a92163e121a,0x2e181e5b1a47df6a,0xaa1bf81e18a88116,0xe10c60c0c6a6a3e1,0xdf651142650f3e63,0x5ba2b0b002ed8ea3,0xe5b1a8001a1e121a,0xf81e1a8160b0e181,0xbd81df2b9b2b382d,0xbde6df4b2b0e22b2,0x2b0e52b02b2b82,0xbfbed2bd81df2002,0x60e2baa3dfd81df0,0xeba77df0b8edfb2b,0x92b13757df1a1df0,0xba757df0035fe6df,0x95eb303eb22b3df2,0x2b107200320422b1,0x2b089c0039c0194b,0xdb3cdb3cdb482df3,0x5e6dfdb9b77df9db,0xb58a0df0edb0f6df,0x5db0e080e5db0e0d,0x3dfba3dfdb2e3c5,0xf0edbb93df1b3dfe,0xb1c0edb8dbdb773d,0x2df2b0820032012d,0xb107200320024258,0xd8682df81373df10,0xb1307eb003eb049e,0xb107beb1f6df24b2,0x107bc57df2f6df22,0xf90b0b3c0b3c0b2b,0x6df6e6df0b0bc77d,0xb0b0e01e0bdb0b3f,0xdb0b0e080b657df0,0xedb3c3c0b0b3c9d,0xdb0b2b3df0bca3df,0xb80bdb0bdb0b0bdb,0x5b1b1badb0b0bdbd,0x1a114411d77df1a4,0x5b100a0e780eb002,0xf1a811a10b0e181e,0x857df01228f8373d,0x3a57df6f6df9105,0x1df2b6b2b03f3305,0x17f6df12b222b127,0x2b22b0b0e21e2b21,0x1dfe67df92b0e52b,0x271df271df0b2b27,0xffb2b60e2b12b1fb,0xab2b2ba00b0b083d,0xe2b0b12b114412b4,0xabab0b12b477df61,0xb0b2b132b32e14b,0x2b2b0e22bc81df2b,0xf0b60e2b222b2b8c,0xffb33fbc81dfc81d,0x61df0b60b0b6873d,0x22668c0b0b0e20be,0xf0b0be61df60b0b6,0x10b0bfbe61dfe61d,0xba397ba77df32341,0xba97ba77df1f6df2,0x410e324ab2b1b2b2,0x1055030031230034,0x4b12b114babab22b,0x4260e212b215b3df,0xb1b1baeb305eb003,0x30330300341145,0x1a81181e5b105503,0x65120bce6df20b81,0xdb3dffb62b60c3df,0x222b3f61df2b1b2b,0x10012b2b3220e32b,0xbf61df002b0e52b0,0xffbf61dff61df0b2,0xeb3dffb61e2bfb3d,0xe3246b2b1b2b0b0b,0x502000e2344342b0,0xe22b0e6b22b6b05,0x442e21c3df7b2b7c,0xf4b12b14c3df6511,0x32b4ab2b1b2b2c3d,0x212b310e413410e,0xb2b1002b0e52b020,0xe15c3df114babab0,0x112b3c3df4b112b0,0x2b9c3df160b0b62b,0x2120e16b16b1e121,0xb66b266b12616121,0x1ad3df221e620e16,0xe1ab16b1331ac3df,0xab6ab616121912b2,0xf836a364b664b6ab,0xd3df6fc3df7bdc3d,0xfc3df6dc3df7b662,0xe66c6d55df62d3df,0x6c666c66c6c7b695,0x9690e67b0e67b98b,0xf3b3bf1f0db80696,0xdf37a0e38d3df7f1,0x56634b7075df66d3,0xdf67b7bf1ff1f500,0x1f7f3df1d3df64d3,0xf1f6cf1f6c0ef1f9,0x7bec3dfacc3dff1f,0x60d3df4b7ca7bc8f,0xc3df68b998b4b67c,0x1f6c6cf1f64b3dfb,0x3df7b9d3df7bc8ff,0x67d3df67cec3dfcc,0x1f68b998b0d3df7c,0xb6967b6f1f2d66cf,0xc913f6bf3df967b7,0x1f66f1f7c6c7b7b6,0xc8bf1f99f1f8b6cf,0x6968b7b97b97b667,0x12416b2b846df12b,0xb0e6b22b1c1f1122,0xe3df1222b112aa12,0xb2116b6b1e1212b8,0x212120e10e6b26b6,0x217e3df6117b7b11,0xdf227c0e7b211211,0x6e3df7c4e3df3696,0xb60e6b117c9e3df1,0x3df27c226b66b226,0xb0e2622661167b5e,0x1220e122121126b6,0x211ed3df16b6b16b,0x117c160e10e6b212,0x7b7b112211cf3df2,0x212121213e3df611,0x6b322cc3df7b2121,0x220e1a226b6b1212,0xb226b6bcd3df0e6b,0x2fd3df7c7c0e6b26,0xb111e3df7b2be3df,0x27b1e27bdc3df7b7,0x1244312ab2b0e27b,0xabab0b12b2b0e122,0x12b1aa12b2b4e14b,0xb0b2b12b12]) Qo QH QJ rfl (by decide+kernel)
def R0:=[Ad::IP,Ad::A::E::U::JJ,Ad::N5,Ad::IV,Ad::Ku,Ad::Jx,Ad::Jc,Ad::Iq,Ad::LX,[Ad,A,E,C,D,0xffff00fcffff00fc,G],Ad::A::KK,Ad::PP,Lq,Ad::Ju,Ad::A::KJ,Ag::Ai::K1,Ag::R::IK,Ag::R::K1,Ag::Ab::IK,Ag::Ab::K1,Ag::Bk::IF,[Ag,H,A,At,E,C,F,D],Ag::Qf,Ag::H::J0,[Ag,H,A,E,U,C,F,D],Ag::H::Lt,Ag::Lg,Ag::H::Iz,Ag::H::NB,Ag::H::Jr,Ag::Qg,Ag::KH,Ag::AF::Iq,Ag::K7,Ag::NK,Ag::A::At::IR,Ag::A::I::IR,Ag::Jq,Ag::A::Bq::IR,[Ag,A,E,U,C,F,N,G],Ag::M9,Ag::Li,[Ag,A,E,C,Cv,F,G],Ag::IV,Ag::A::Lu,[Ag,A,E,C,AH,F,N,G],Ag::Ld,[Ag,A,E,C,F,S,Al,G],[Ag,A,E,C,F,S,N,G],[Ag,A,E,C,F,B8,G],[Ag,A,E,C,F,AP,G],[Ag,A,E,C,F,Ci,G],[Ag,A,E,C,F,Di,G],Ag::JI,Ag::Jy,0xff000c00ff000c::Iq,BS::IK,BS::Jw,Gs::Iq,BB::IK,[BB,A,E,U,C,D,Al,G],BB::N5,BB::A::E::HH::Ip,[BB,A,E,C,FL,F,D,G],BB::Iq,Ai::Oc,Ai::MC,Ai::NH,Ai::IK,Ai::LZ,Ai::NL,Ai::Qb,Ai::Ks,Ai::JB,Ai::A::I::KK,Ai::Ji,Ai::A::DY::IC,Ai::A::Bq::IC,Ai::A::E::0xccffccfcccffccfc::Ip,Ai::Jk,Ai::A::Lk,Ai::A::Kc,Ai::JV,Ai::Qh,[Ai,A,E,C,F,EQ,D],Ai::Iq,Ai::LX,E7::Iq,E7::IN,Dp::Jz,Dp::IF,Ej::Iz,Ej::IH,Gu::KH,Gv::IK,Ek::A::E::PH,CO::Jp,CO::A::Kk,[Gw,A,E,C,AE,G],[El,A,E,C,AE,Y,D],El::Jo,El::JU,Dq::IK,R::0xc0cffff00000000::Io,R::Ak::Jz,R::H::AN::IS,R::H::Mt,R::Ls,R::H::A::CT::Ir,R::H::Jh,R::KC,R::LK,[R,H,A,E,C,FO,F,D],R::Lg,[R,H,A,E,C,F,D,Ci],R::H::Jw,R::LY,R::P5,R::MK,R::H::A::Br::Ir,R::P6,R::AN::A::LA,R::AN::A::ID,R::Ax::A::Iy,R::CP::IW,R::AL::IW,R::OC,R::KL,R::NC,R::P7,R::M1,R::N8,R::P8,R::Oa,R::M0,R::Kz,R::N9,R::A::Mm,R::Ld,R::ON,R::A::JH,R::IU,R::Jw,R::P9,R::Kb,R::Ju,R::A::Qa,R::A::Bi::Ip,C4::A::E::K0,Cn::IK,0xc0f0c0c0c0f0c0c::Iq,GH::IK,CD::IK,CD::Jc,Co::JV,Co::Iq,Fb::Iq,Ab::0xf00ffff00000000::Io,Ab::Ak::N2,Ab::Ak::Jz,Ab::H::AN::IS,Ab::Ls,Ab::KC,Ab::PF,[Ab,H,A,E,AX,F,D],Ab::LK,[Ab,H,A,E,C,D4,F,D],Ab::Lg,[Ab,H,A,E,C,F,D,BI],Ab::H::Jw,Ab::LY,Ab::P5,Ab::H::Pp,Ab::MK,[Ab,H,A,E,F,S,D],Ab::P6,Ab::A0::IN,Ab::AN::Le,Ab::Qb,Ab::OC,Ab::KL,Ab::Qi,Ab::N8,Ab::MD,Ab::P8,Ab::Oa,Ab::M0,[Ab,A,E,C,DB,F,D,G],Ab::N9,Ab::A::Mm,Ab::Ld,Ab::A::JH,Ab::IU,Ab::Jw,Ab::OO,Ab::P9,Ab::A::K9,Ab::Kb,Ab::Ju,[Fc,A,E,C,Bn,F,D],DO::IK,0xf00fff00f00fff0::Iq,A8::A::E::KN,A8::Iq,A8::Kb,Dr::IK,Ak::Ay::Jz,Ak::Qf,Ak::H::J0,Ak::ML,Ak::H::Lt,Ak::Lg,Ak::H::II,Ak::H::IH,Ak::Qg,Ak::KH,Ak::Ae::A::I3,Ak::K7,Ak::BK::Iq,Ak::NK,Ak::A::At::E::I3,[Ak,A,I,E,U,C,D,G],Ak::A::I::E::I3,Ak::M2,Ak::Jq,Ak::A::Aw::E::I3,Ak::A::Aw::I3,Ak::A::E::U::I3,Ak::A::E::AG::I3,[Ak,A,E,C,Ce,F,D,G],[Ak,A,E,C,F,B6,G],Ak::Ld,[Ak,A,E,C,F,Ci,G],[Ak,A,E,C,F,BI,G],Px,Ak::II,Ak::JI,Ak::Jy,0xf0f000c0f0f000c::Iq,Ff::Iq,Ff::JI,Bk::IK,Bk::Jk,Bk::A::E::0xf000f300f000f300::Ip,Bk::OP,Bk::Iq,Bk::Jz,Ay::IK,Ay::N2,Ay::LZ,Ay::NL,Ay::Ac::Jz,Ay::Ae::Iq,Ay::KL,Ay::Ks,Ay::A::Ho::IC]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uh:LevelN true Ql 7 R0:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 6242 [0x2f0df2b6b2f0df2b,0x21153f2b0e22f0df,0x6b1fb2b7b2b22b0b,0x6ba1dd3dfab2f0df,0xdf9b6b2f0df2a0c,0xdf7b6b2f0df6c22f,0xfce3df1a1a16b2f0,0xdf7b10e3df21fe3d,0xe3df22e3df4b1a21,0x21dfaa21df7ba2ad,0xb2a21df7b2ec3dfa,0xc3df27c0e1782df8,0xababfc3df167b299,0xab1ab6b3e16117c1,0xf3df9112b4e14b2e,0xdf6117b7b112211d,0x7c4b4b7c5f3dfbd3,0xdf882df4b0d3df4b,0xdf2b2b53f3414977,0x2b53fff3df1216d3,0x6b51df6b51df1e16,0xf6b51dfb51df6b6,0x6952df6112120e15,0xf1e629627d3df1e,0xe121216b5b5b6b65,0xb6b11268861e2124,0xc1f1120e10e6b216,0x2d3df7b7b12b62e1,0x112211ef3df2117b,0x63228c3df6117b7b,0xf3dfde3df8c00102,0x2b91f7b2b12b1295,0x443410e3246b2b1b,0x2b2b105502002123,0x2b2e1c1f110e6b21,0xb121213d3df7b12b,0xb312b32b2b222b12,0x2b2b3b1df0311232,0xf2b1fb63b1df0b6b,0x2b266112b2123f3d,0xb2260b2b62b620b,0x6b96b0b91e22b0e2,0x298b6160b21218b9,0xde3df267b7b6222b,0xf3df162b925f3df6,0x21218b66b669b928,0x1e60e262660e260e,0x2b212b2113f0e67b,0x28b96b2b2b9b97e2,0xc2922124f3df2b12,0xf90e21198b62b2b7,0xb6b2b2b7b2b6982d,0x1162bc1f10e216b2,0x6b122162b7b2b1e2,0x61e6b626b1e26b66,0x662e212121212121,0x6b2b3e25d3df667b,0xe231977df3116b2b,0xb2b2b6b7b2b7b2b3,0x7c122c1f120e6b26,0x8d3df7bac3df2b2b,0xb2b222b7b2b7b1e2,0xf3df2b2c1f26b2b6,0x7b2b7b2b1e27c2bf,0xe6b26b1e21e6b1e2,0x3e29d3df2e7bde23,0x5274df562f051a00,0xf507b44df6c44df7,0xdfb3f2202374dfb3,0x72f05636d74dfbc4,0x72f1abf01f85df7d,0x29beb2200229b211,0xb228b2e9b0011002,0x15df321fdb104df8,0x5950db5075f8b35b,0x2c79ac095df50fd7,0x4df8dc3f0b04df9,0x3455df90fdb2c502,0xbc404df50e4ffbbc,0xfd3e0db50fd0e0db,0x4f0503366195df05,0x295df0505404dff,0x50dd0050075dd50,0x8104df00502edd0,0x30f0df500395df05,0x1e0500f0df005003,0x8058b002e0f0df5,0x631e11e5b1e08080,0x5bfd2e0580010036,0xe01bc01005b5b15b,0xdfa41145b1b1b5b0,0xe7880e1ebaeb7c5,0xe181e5b1cc5df8eb,0xdf8eb804df173df2,0x2df8eb8811eb1204,0x3de5df32af5df3a8,0x8006f05201be5df7,0x1145b1b1b5b1e070,0xd2e08800100a66a4,0x12c01001105b5b1f,0x704b1e01eb0273df,0x34114ab1b1beb1e0,0xfd2e054b00100366,0x1eb0100ebab1abab,0x4df9b9975f0520e0,0xbc3f1205904df080,0xe6df34114ab2b1b2,0xe72b2b0e12b32bb,0xab0b2b1de6df4b2b,0xf4b0ba04df114bab,0xf4b0e0b112b1304d,0x937df57f0052c82d,0x6836e4fc04df050b,0xfc04dff04df704df,0x2a37df3d82df404d,0x520027df73227df3,0xe82df504dfd04df0,0xa0b800a0ba0b5b5b,0xa811001185b5b15b,0x917df64e77df0011,0xf014df67a17df262,0x63a6f82df202604d,0x92df05201167a2,0xf2b3b2b85f80e050,0x32b634b2b92b6b1d,0xdf02b1e0dc02b0e0,0x50b000bfb02b6b1,0xf0330afd4e02b0b0,0x44ab2f4f011c04d,0x104b000b2b102010,0xf2b0e0104b0b02b1,0x2b002b00335b1d,0x20fb000b2b5b1df,0x644ab2fd2e010fb2,0xebab10070201002,0xb20e0104b20104b0,0xb10e02001003344a,0x104b20104b00eba,0xf241145b21b2fd2e,0xe070200100a2b37d,0x10100118005b5b11,0xfd4e0108eb0373df,0x38cc37df31e11e5b,0x5b5b11e080800100,0x201f04df1011800,0xb2b1b2bfd6e01008,0x2b17e032b634114a,0xe04b0b02b14b000b,0x3b65f0e050414df3,0x366377b7b765f3b,0xe0fb00714df65f4e,0x2e65ffd1e0814df0,0x14df0dbdb314df00,0x3df65f3c3c65f001,0xdf17f57d6df99a0,0xe65f0914df3e058a,0x4df0514df0065f00,0x1df0214df0dbdb61,0x2bfd2e0914df0024,0xe032234114ab2b1b,0xb000b2b11e0502b4,0xdf1e0192df4e04b4,0x75571d0df3b3b1d0,0x7b01d0df4e03663,0xdf7b7b02e1d0df1e,0xab0e0100473dfa14,0xeab1661b14df11ab,0xb0e10e012b0e14b3,0x92df4b4ba14df4b4,0xe2b07b10012b362,0x1146b2b1b2b012b3,0xb0022b17e032b634,0x74df42e07b2b0e16,0xdf0b02b6674242b4,0x4df2b683495dfd14,0x6091df6650f33602,0x91df1e02b2ba24df,0x50f0e650f6091df0,0xdf1e080124df066,0x7b7b7fc0df3b3bfc,0xfb0fc0df4e035537,0xe14df02efc0df1e0,0xbaf5df30066113df,0xf0fb234df2b97232,0x66df263f9724966d,0xf2b07b2a16df2144,0x2230624df0fb034d,0x90fb924df2b21f73,0xb0b0324dfbdac724,0x1e0424df1a2b2b0f,0xfbc0df624dfb24df,0x22b22b999cf9cfd3,0xcfc24dfbc0dfa911,0x9cf524df224df0e9,0xe0e24df662b2b3e,0x824dfbc0df0724df,0xb0bd14dff24df00,0xfbc0dfe14dfbc0df,0x42bc0df392dfbc0d,0xb0b0063f6d6df72b,0xf0fb92b074242242,0x63f2b97b422bb24d,0x2b0fb0b0690f8320,0x4df434df05203df3,0xb602b65322b95ff1,0xf24df6712212420f,0xfb0e081002b334df,0x92b9a1df2b2d2b00,0x90f2b62b6d6df2b,0x2b9a1df1e0502b0,0xb62b2bc24df00bfb,0x4224bd2b1b2b4e0f,0xbd1e0502b4e03223,0x62b2b63ffb000b2b,0x300332b2b36e0fb,0x1df0b2baa1df2b2b,0x62b62b134dffb6aa,0x2b660b60e02b02b6,0x32b6342246b2b1b,0x26b0026b2b2b6b7e,0xe07b62b2b534df1e,0xb62b1e26b2b6b2b8,0x666b1e25e0534df2,0xbe01e206b5e0206b,0x3df0b115b5b6e07b,0x5b005b0e011e040,0xa934df01001015,0x13e5b4e0105734df,0x1100a303df0ba1e,0x1e1a5b5ba1e1055,0x1e101105e100e55b,0x860110834df00e50,0xba66a5b168505066,0x110b161e163e15b5,0x18e053e052e02002,0xe05b01e1a5b5ba1e,0xa012e01e13e05e11,0xb0c11b1b41b1b41b,0x2f0ceb115b5b92f5,0x7bb7a34dfbb0ceb3,0x5b0c0e5b6e1babb7,0x60550492dfbb0cbb,0x55df80e67b6cb63b,0x8b6a6966cb65005d,0xa1df5e57a1df66a9,0x4df90607795bb667,0x3df64b5564b559b3,0xdf7acbbbb500562c,0x7acfa6df8ac77907,0xc34df7bb1d1df7bb,0x7a760e70ebb8bb77,0x34dff34df70e0778,0x9a8d34df0e7877ae,0x6e47df6652e70c68,0x77a760e70c0ca66a,0xa6a66044df80e686,0x211e21e15b2e2600,0x1e1a5b5ba1e13e21,0xf3e8de11e85b815b,0xe6164b63e18144d,0x66abab117b691e61,0xe160e160e19ab5b,0x85b66969118c3df6,0x6044df68661e1886,0x6a1e18c9f6886181,0xade13e5b15b1e1a6,0x6067164b63e16a6,0xb15b66ab17b69166,0xf165e16160e19aba,0x70e570600918c3d,0x515dfbb773b3b770,0xb65570e0758760e7,0xbbb6a6344df6677b,0x79b79b705506677b,0x8b620024b70b70e2,0xe279b269b71e2766,0xdf9a4df02024b270,0xf3777beb654dfe54,0xb3797a7333b7115d,0x7b7733b39977b3b3,0xea7b0c4ba4b3b3b,0x4df770c0cadb8b4b,0xe0ca7733a3b67fd4,0x44df6154df315df0,0x3bb707704ba44dfe,0x6db0e76bb66730e0,0xa73773bbbb6bb73b,0xc0e7a7a737373bb7,0x1e7d54df7dbbbbb2,0x3bf0f354dfa844df,0x7730ebbabba773b7,0xf70a944dfaa77a73,0x505005377b60e721,0xf6c80df7509c80df,0x5df5db7660db854d,0x7644df7844dfdb55,0x7500550a54df50,0x54df855df6dbdb8b,0xdfa1fa55df00750b,0xbb77663744df7944,0xe76bb6974b701e3,0x7b73398b6bb77b69,0xb0e6db63c6070766,0xdb3b3b6db6db1e7d,0x550aa37b733c3c6,0x2a60b632333b63b6,0x2633b0e2333b6200,0xdf7576df2a33233b,0xf54df31dd5df4776,0x7c54df13242592df,0x1b20e1216b12167f,0x2666b66b26a44332,0xe0e16df6226b6262,0x6b66b0e2113321b1,0x1200e2f44df1e6,0xb121692df41736df,0x17b02002e1216b16,0xb26b6b41243321b0,0xb43322744df7b0e6,0x576df41414341b41,0x1133431b1b747424,0x42c36770e3761b1b,0x1554df054df43b2c,0x20e1ab1f0f7d14df,0xc6df4c6df0e120e1,0x14b1eabebabab115,0x4baaeb554df1122e,0xf4beb4b4b11944df,0x550276b76b7792d,0xb67220024b70b722,0x266270e276b266b6,0x760336b76b724b2,0x6b6722002a74b732,0x70e273323726b263,0xe269b69b6220e3,0x2002037df60b6055,0xe269b28b669beb2,0x4c62654df22662eb,0x66550668b6561df6,0x4c8b5005137df6fb,0xdf8b6561df6561df,0xb254df0e68b66561,0xdf778b6573df0e68,0xb6242424a2b8b754,0x5082b2b60e269b69,0x28b669b4b2200205,0x2b6226624b0e269b,0xb2d57dfe37df02b4,0x2b636333b63b624e,0x3b3b0b006066082b,0x363aa33630e3b663,0xaa42b4a2b6954df3,0x7454df0b0040b024,0x57df636333b63b66,0x33b3b05505005a64,0x66aa33633b63b3b6,0x3c4d0df6c80df1e3,0x4df99dbdb4d0df3c,0x5d37dfb8f557df34,0xf55854df0e0a54df,0xd0df3c3c8b00c80d,0xdf354dfdb99db3e4,0x766e44dfb54dfd44,0x554df647df050667,0x6b16b1a1f33f44df,0x121147df12b120e1,0xe6b26b6b127b1512,0x22a44df7b2120e10,0x2122e131336b16b1,0xe6b26b31b27b17b1,0x7b33213424133130,0x220e121216b12233,0xb44330e6b26b6b1b,0xb0e266b622b44df7,0x6b66b266b1b0e260,0xf60e2e54df661133,0x55347df563e5171d,0x56c66171df6171df,0xdf06021f7b6171df,0x264df1e5064df164,0x364df50056db3df6,0x70333b73b7078b05,0x3b5005874b7000e3,0x53b373b553578b3b,0x6b61b655a733733b,0x200242b2b4223223,0x1e26b66b266b0550,0x7bb73b707db02266,0x5077b033777b6737,0x64df0e7dbbbbb500,0xebb4bbbbb7bbfc6,0xb73b707db09987a7,0x5877b72e370e33,0xf964df377db3b3b5,0x8733732e3b373b77,0x7f7bbf4047df0043,0x4df6f64df3234337,0x3b1b1b3b9c3df1e6,0x24219c3df1418e3,0xe3b13b313b055020,0xdf3311074df11332,0xbeb892df4b0e3174,0x432233113ab1b1,0xab1abab055010014,0xb2374df114babab2,0x69b6055022274df4,0x6200280e64b226cb,0xe6cbcb6cb6866cb,0x69c61df65560e068,0x61df0e680e600633,0x366b74df66874dfc,0x74df7d0e6c61df63,0xd574dfc61df7d666,0xdf30b684df18c017,0xa33773ba3a77b574,0x74dfadb3b3b34b8b,0x3b7d33a633b3a5fe,0x84df5056215df51e,0xb8974df63184df64,0x366dba15df57b607,0x630e034b6cb60660,0xb6a6db6686db6006,0xa556a883863a6cbc,0x7f3b3b000e3aa93b,0xdf0e3b37d7dadb31,0x317f5005633a3a74,0xf806636617f65066,0x36650636db686890,0xbdb255df00605506,0x650915df7b6366d,0xf0563a84df355df0,0xdf774df4b87f455d,0x5df63c6060663574,0xe6dbdb600db0e681,0x3db63c3c6db6db81,0x7667ec6766dbdb36,0xc68b633075df0e67,0xec3b3b6b84df3e6e,0x7d4b0e6aa33ecec6,0xf1e6cb601e3cb1e6,0xa33a6cbcb6a6c84d,0xeb2263b63b605506,0x368333b620020e36,0x5b15b11e3633b3b6,0x385df1485df132e1,0x33865b5b33136161,0x76df1a5f2d76df68,0x436df0168202621f,0xb121126df1a92df1,0x7b02000e12b1ab16,0x114b2eab1284df01,0xb774df4b4b1673df,0x4396df22bf4b4b14,0x6b6753df1496df12,0x4b0e6055072273d6,0x9c63d3d62260e062,0xb24b4b0b1e68663d,0x6b6874df29eb021e,0x20e36076072273b6,0xdf333b3b633b6200,0x91df69b633636884,0x21c6055066eb2262,0xf66291df2260e06,0x9c60b4e6291df9c5,0x1df64c69c684df68,0x55066096df68b6d6,0x5560237df0651c66,0xdf7d6d61df6d61df,0xf80e67d6fb2e6d61,0xdfeb124eb27d784d,0x2b4b226cb69b6a74,0x66cb20020550862b,0x8c68662b62b60ecb,0xb6b74df32bf74df1,0x600e32b4b6963b63,0x360e3b6630b00606,0x4df0e60e360e32b3,0x668630b0010b0698,0xe36196df6963b63b,0x63b3b63055050050,0xf60e3662e363363b,0xd0df3c3c7d0df617,0x4df296df99344df7,0xf5005dbdb8a0dfc8,0x3e7d0df837df0017,0xfa84dfe74dfb84df,0x3dfdbc84dfdb184d,0x67d674df7d667d77,0x16820012066817f6,0xb1df687f31937df0,0xc55228c62b2beb69,0xf584df50f69b1df9,0x6b1669c0e633084d,0x121918c12b2e1ab1,0x3284df14b2eab915,0x16b19c4b974df4b3,0x910e31596df1213b,0xf1132e3b3917b121,0x1e3e84df3313ac3d,0x92df4b4b1c74df4b,0x6571df5e5571df6b,0x6571df58d66571df,0x3df655966f84df8b,0xb0500560090f5587,0x30787b73b83b808d,0xdb353b3b50053303,0x834b3b583b3b3558,0x2240b1b1ba55334b,0x5501001300303304,0x210b0b3e30e3b0b0,0x4df894df994df312,0xf61b6294df1e2b69,0xe2632b2b4224fb0d,0xfb0df05502002360,0x94df50f6fb0df9c6,0x69c62b62b6594df8,0xbfb0df69c394df1e,0x2b2b1221fb0df6b6,0xf955921928ca94df,0xfb0df9cfb0dffb0d,0x94df994df7dfb0df,0xc2b703df2ba94df7,0xdf7d194df7d7d9c9,0xc63b605509c9c494,0x5374b366367b3e,0xc6ec6b94df66ec65,0x68b4b6aa7b6ece,0x635db7595070030a,0xdf2c775a35df5ac7,0xb3a4df07a4df8e15,0x94df8b5036c94df3,0xb3bbc0e8bce94dfd,0x45df3bcbcc35df3,0xfbcdb3fb3b3b33bc,0xf392e3b3dbbc8a4d,0xdf30e03634bfd94d,0xf85065df508bcf94,0xdb065053db8145d,0xdf5db5445df765df,0x5500500536db545,0xb0db00500593c50e,0xdb0db050db08b0d,0x1e036db9603c6db0,0x431df50e050114df,0x50431df005850059,0x4df9900e431df1e0,0xdff94df00313dfe9,0xe080600500303574,0xdf10016913b65b61,0x632e033b00316595,0xb1bebbc1e0300e3b,0xb141feb46b6b44d1,0x1ebeb9d5dfdc5dfe,0xdfcceb0e7ebebaa1,0xdf0a4df0e4deb5c5,0xc94df5debaeba973,0x9b0e25d1eeb1a4df,0xb00e20e020021100,0x208b02a4df8b009,0xb44d61b61e07061e,0x616f66df100467,0x60e0eb4d4d2e064d,0x6df12c76df1eb1e0,0x706020876df71b7,0x100467b43b61b61e,0xe033b00316486df,0xdf9eb1e033603b63,0xf87b6df10f105886,0x4a4df620a4df2a6d,0xf10b2707dfd94dfa,0xb0521a4df9b8a6d,0xf90e2a293e2eb9b2,0xb8b0e9b20eeb9a6d,0xaa2ebeb2ebeb0e20,0x43b1b1b0be94df8b,0x3312b2b130b40beb,0x9e6dffb0b0e70b0b,0xb30beb0e3b0b0b3b,0xb929fb2e0b1e30,0x7b1df0b20beb0522,0xe00b000b11000b9,0xfb022ebfb007b1df,0xdf0e020fb06a4df0,0x4df3059c317dfa57,0x52a4df6a4df0e0f9,0x37df712b57df11e0,0xba0ba0b003b0b200,0xe33b3b0ba0ba0b0,0x3b63b61e033a1e3a,0x6082b2b6004b696,0x36300b3b0031e09d,0xba4df000b1e030,0x2022d57df00449b2,0xb006038b00eb0070,0x61100698b1df6000,0x3dc008b1df0e0600,0x1e53b2e50020060,0x31e3b500e501e50e,0x303b0e60a3b3ba1e,0x30660a413df8ba1e,0xdf2e50660033062e,0xe00e5117df55f31,0x3c8b8bdd927df3e5,0x1df3cf31dfdb66db,0x1df00f31df3c3cf3,0xb3a4df8b66db3cf3,0xb005a4df8b513df8,0x74df6db68a4dfdb8,0x14df00aa4df50056,0xdf10042249b21b22,0xeb1e070200212e57,0x1e02008b03008b00,0xf10019913b5b5b3b,0xe080dc00318cf57d,0xf4a4df3b003b3b31,0x21e031e0330b613d,0x10042244d61b61e0,0xfb000b5e012b2b,0x2244d61b6000b006,0x5060062e01221004,0xe06dc00eb64d1e0,0x4d1b1beb1e0eb006,0xa12e57df1004224,0xeb4d4d1e070eb0,0xe0eb00dc0e0a00dc,0x3553e51df63b65,0xe51df2e086165df6,0xe51df00fa4df0060,0x6ea4df7b60e51df6,0x61c57df104df0e0,0x620612bea4df07b2,0x32236b61b62eb12b,0x266b5e012b2b100,0x1df00200600226b0,0x1e0110022531df53,0xbeb22dc000e531df,0x2f63b62e020dc00e,0xf2e0355300767b72,0xf22f6622f1e06022,0x3b4df9660b4df022,0x2f22f67e06a73df6,0x1b4df69622f22f62,0xf6e03b4df64b4df6,0x2e22f9922fde022,0x13df92b4df1e022f,0x90dc24386df5e097,0xfb4df62436c76df1,0xdf00c4df4c4df129,0xdf612213412009b4,0xc92df0bb4df9ceb4,0xb6b931df21226df2,0xf5e0122100931df6,0xdfcb4dfab4dfdb4d,0x2bdc000e931dfbb4,0xdc2494e0dc0e02b,0x1b4df6420b4df]) Qo QH QJ rfl (by decide+kernel)
def R1:=[Ay::JB,Ay::M8,Ay::A::Aw::IC,Ay::Kr,Ay::A::E::0xcfcfcfcccfcfcfcc::Ip,Ay::Jk,Ay::Lh,Ay::OQ,Ay::A::Mm,Ay::Na,P4,Ay::M6,0xf0f0f0c0f0f0f0c::Iq,H::DP::Io,[H,Fi,A,E,A6,C,F],H::Fi::Lt,H::Fi::Is,H::B2::Is,H::LU,H::Pq,H::Jn,H::0x3000300033003300::Io,H::Ax::Ac::Iv,H::Ax::IT,H::Ax::A::Bh::Ir,H::Ax::A::Ja,H::Ax::A::IX,H::Ax::A::K8,H::Fn::Io,H::C6::A::Ja,H::C6::Io,H::CP::Io,[H,Ac,A,At,E,C,F,D],H::Ac::J0,H::Ac::Jh,[H,Ac,A,E,U,C,F,D],H::Ac::Lt,H::Ac::A::Ja,H::Ac::Iz,H::LV,H::Ac::IH,H::C7::Io,H::AL::Io,H::Ae::Io,Lo,H::Pr,H::Aj::J0,H::Mr,H::0x3f003f0033003300::Io,H::BK::Io,H::0x3f0f3f0f33003300::Io,H::NF,H::A::0xc000c000cc00cc00::It,H::A::At::Jv,H::A::At::I6,[H,A,At,E,Y,F,D],H::A::CT::N1,H::A::CT::IX,H::A::Hp::It,H::Or,H::A::I::Bh::Ir,[H,A,I,E,AO,C,F,D],[H,A,I,E,Br,C,F,D],H::Ps,H::A::I::LO,[H,A,I,E,CU,C,F,D],H::A::I::E::IX,H::A::I::Ja,H::A::I::Iw,[H,A,I,E,C,F,D,W],H::A::I::Jv,H::M4,H::A::I::I6,H::LQ,H::A::I::JQ,[H,A,I,E,C,AY,D],H::P2,H::LR,H::Pt,H::A::Ht::It,H::A::BA::It,H::A::BA::Jl,H::A::Cc::Ja,H::A::Cc::It,H::Ln,H::I9,H::Os,H::A::Bh::Ja,H::A::Bh::N1,[H,A,Bh,E,C,F,Al],H::A::EC::It,H::A::DZ::It,H::A::Cr::It,H::Oz,H::A::Aw::It,H::Mj,H::A::E::Cd::Ir,H::A::E::Hz::Ir,H::A::E::Ap::Ir,H::A::E::Ct::Ir,[H,A,E,FG,Br,C,F,D],H::A::E::FG::Ir,H::Mu,H::Jt,H::A::E::FH::Ir,H::Mx,H::A::E::Bi::Ir,H::A::E::Br::Kf,H::A::E::U::N6,H::A::E::U::Pd,[H,A,E,U,Y,F,D],H::MJ,H::A::E::A6::IX,[H,A,E,A6,C,F,Ea],[H,A,E,A6,C,S,D],H::A::E::EH::Ir,H::J9,H::A::E::0xf0c0f0c0ffccffcc::Ir,H::A::E::CU::Kf,[H,A,E,HM,F,D],H::Nc,[H,A,E,C,D2,F,D],H::L4,H::LB,[H,A,E,C,Bn,F,D],H::Md,[H,A,E,C,Cf,F,D],H::A::E::K0,[H,A,E,C,AE,Y,F,D],[H,A,E,C,AE,Y,D],H::Me,H::Jo,[H,A,E,C,HW,F,D],[H,A,E,C,0xfcccfcccffccffcc,F,D],H::A::Kk,[H,A,E,C,DB,F,D],H::A::E::PH,[H,A,E,C,Y,F,Ar,D],[H,A,E,C,AQ,F,Ar,D],[H,A,E,C,AQ,F,K],[H,A,E,C,D5,F,D],[H,A,E,C,De,F,D],[H,A,E,C,H0,F,D],[H,A,E,C,Df,F,D],H::Mo,[H,A,E,C,F,H3,D],[H,A,E,C,F,B6,D],H::Mf,[H,A,E,C,F,0xff0f0000ff000000,Ar,D],[H,A,E,C,F,H5,D],H::Kn,[H,A,E,C,F,Ar,AY,D],[H,A,E,C,F,Ar,S,D],H::Mg,H::A::E::No,H::Mh,[H,A,E,C,F,0xffc0ffc0ffccffcc,D],[H,A,E,C,F,H8,D],[H,A,E,C,F,H9,D],[H,A,E,C,F,AY,S,D],[H,A,E,C,F,0xffcfffcfffccffcc,D],H::MR,[H,A,E,C,F,BH,D],H::Qj,H::P3,[H,A,E,C,F,S,D,K],[H,A,E,C,F,DE,D],H::J7,H::KU,[H,A,E,C,F,Ea],[H,A,E,C,Ar,S,D],MZ,[H,A,E,D2,F,D],Mi,H::JN,H::A::Br::IX,B1::K1,NE,C5::Jp,C5::Iz,Fg::Iq,A0::Iq,A0::LX,A0::IN,A0::M6,A0::Kp,B2::BT::Is,B2::Qg,[B2,A,E,U,HJ,C,F],[B2,A,E,C,F,S,G],B2::Jy,DQ::Jc,DQ::Iq,Fj::Iq,CE::JC,CE::Iq,LU,BT::Ac::Io,BT::JU,BT::Iz,BT::KU,GM::KH,Bb::KH,Bb::J::KR,Dt::Jn,J::AN::IC,J::AF::IC,J::Ac::I::Ip,J::Ac::IC,J::Aj::IC,J::Aj::KR,J::Av::It,J::I::K3,J::I::K2,J::I::IB,J::Ka,J::KP,J::E::Mn,J::E::IB,J::Od,J::KM,J::E::IL,J::K3,J::Oe,J::E::I2,GQ::IC,AN::K7,AN::Kr,AN::IV,AN::Jw,AN::JI,0x303030f0303030f0::Kr,0x3030ff303030ff30::Iq,0x30f000f030f000f0::OA,AF::Ac::JT,AF::ME,AF::Aj::Iq,AF::Aj::IF,AF::K7,AF::M8,AF::A::KM,AF::Kd,AF::JC,AF::JI,A3::Qe,A3::JT,A3::Iq,A3::M3,Ax::Ac::A::I3,Ax::0x3f0f3f0f00000000::Io,Ax::Ld,Ax::IU,Ax::Jw,Ax::A::PV,Ax::A::N7,Ax::A::OD]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ui:LevelN true Ql 7 R1:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 8482 [0x66b4dfcd12243224,0x2b4df0dc9c07b4df,0xdf99bb4df9ca1221,0xdc09642243224d92,0x1b1b731df09b4df0,0x122b1004294731df,0x99dc000e731df5e0,0xe02b2b0dc9b4df0,0x9c02b3294264e0dc,0xdc003003b4df60dc,0xc4df403df116f0e0,0xc4df3260734df005,0x4b4df2b02b8b4df1,0x4224cd61b691221,0xc009c6cd5e032230,0x62b14e060e02b2bd,0xf0b2bba1df030013,0xe02b00e2bfb6ba1d,0x32236b61b0e60b61,0x266b5e032b2b300,0x2e060e02b2b226b0,0xcdbfcdb1e7db3c77,0x5737007db3b3b3cf,0x50050fc7b033db0e,0xdbcbfddb992e3cdb,0x1e0cbcb80800e8db,0x4b8cb8cba8cbcb88,0xdb8a00a5584b884b,0x50552e050e0fddb0,0xb0f01dfdb0dbfd05,0xf2e580db00e54b08,0xb4b0e50e05e5f01d,0xf0ccbf01dfa4b8b8,0xfcbcbf01df8af01d,0x4b4b8a4b8ba8f01d,0x8b4b3e3b3e58aa88,0x85c1dfdb83534b8b,0x3b1e51e31e53b2e5,0x3381e3b833b1e31e,0x501e384b4b80e38b,0xb050db08b0db0db0,0x3b3b3c0fd2e0db0d,0x51e0355377b7b7db,0x50050e3cdb1e050,0xdf75d4df7bbbb005,0xdf0e7c34df7cc0c5,0xb7bb05f4b5df83d4,0x7a7a0e70ebb8bb73,0xf771e4dfdd4df778,0xe7877a1d4df2d4d,0xfcc84d4dfa8fc4df,0x5dfcc4dfbbbba34d,0xdf81e7cc6d4df779,0x8d4df8cc2e4dfbd4,0x3fcc1d5dfcd4dfcc,0xcbba7bbbb79d4df3,0x4dfec4df8cbbb8a0,0xbbc32dfd32dfbbdc,0xdf7874b7a7ad4df7,0xa7d4df80d4df7ed4,0xdfafd4dfa8b73dfa,0x9204df80e4df8c94,0x8cb83b8991e8db98,0x5580e0858835537b,0xe7b8aa98bcba7b4b,0x9bf5df997b7b6c90,0x7b2c7b7b0e07b9,0xf7b7b7e4df6c7b7b,0x98b6c6c90e7b8e4d,0xbb8991e7bb9898b9,0xba7b0e789a878078,0x9ec97b77a1e798bb,0xcec94b00771e9779,0x807b7b4b94b998be,0x3b99a7b6c9a9acac,0xc6c0ea33aa33aa3a,0xbaa90ea7ba98b7b6,0xb0e89988cb97b9a7,0xb8aa98b7b4bcba07,0x58955cb980907b97,0x3663087b0cb83b85,0x557795cba5000e5,0xdb7b913df7ac0db8,0x997b7b97b6c98090,0x36737b7b6c7b3b7b,0xb6c500577b0e07b8,0xb644df7b98b6c6c7,0x9a0707b9813df0e7,0x3666ca3ba99a7b6c,0xa7b6c50057338366,0xdbaa7b9aa6698b6c,0xf855df106df7b21f,0xdfac086df7ba715d,0xdf365df206df0906,0x77b500d4df6c8025,0xfe90dfe90df2c2c9,0x1f4df77d34df506d,0x6df2cee4dfde4df,0x25df2ce90df0e2c6,0xf925df2c2c525df8,0xfe90df772c2ca25d,0xdf2c1ee90dffc4d,0x2c0e0fe4df7b7be9,0x90f4dfc73dfce4df,0x3a06dffb90fdb2c9,0x8e35dfbc335655df,0x5b06df0db50ce4df,0x4df8245df85755df,0x65dfd06df0db50de,0xf735df5db5f25df8,0x6df507b2f4df1f4d,0xaa65df36e06df618,0xe05007b4f4dfa565,0xf05090902d08d050,0x2d500b06df0d06d,0xee4df00e2d01e560,0xdf1e050314df0079,0xf00331df50050331,0xf05035df81e5955d,0x7990f4df900e331d,0x57b0e051e05f4df0,0x6df7b07b0e06c1e0,0x3006c7b3b7b0e021,0xc65df565df7b8367,0xc7b1e0d25df87b7b,0xb8f4df7bdb08b0e6,0xb0e06c2e077b1e07,0x7b3b7b00d16df007,0x7b665df83553006c,0x608b6c6c7b6c1e08,0x2e08b2e07b9f4df6,0xc7b3b7b007b2e06c,0x77b0e57b83663006,0x8b0e6c7b7b6c1e0,0x7b7b744df7baf4df,0xbf7b7bdf4dfcf4df,0x7b006d0dfae07b5,0xf4df7b6c7b6c7b7e,0xf005df7bbf4df7bf,0xdf4dfcf4df7b205d,0xf6c6d0df6d0df1e0,0x6d0df6c6d0df6d0d,0x6d0df06c6d0df6c,0x73df105dfef4df1e,0xdff46df5e0774dfd,0xdf7b05df7bbbb444,0xf0e7e34df760f556,0x7d05dfbbbb8905d,0xdf7bb78a05df2c7,0xbabb771d4df7bbab,0x877a87a7a0e7bb8b,0x656dfac686dfa877,0xc70e3f056dff34df,0xd05df52d4df8d892,0x60f3e58a05df2c77,0xdfab0dfbbbbab0df,0x5df80e578b8b7ab0,0xe5ab0df2e5860fc0,0xcbbab0dfa78b8b7b,0xbbbab0df8aab0df0,0x74b7a78b78ab0dfc,0x8977cb980908aa88,0x663087b0cb83b899,0x9cbcba94b5005773,0xb373b3b80db077aa,0x3b83b8e9fa76df8d,0x3b3b50053e3787b7,0x8833770e34b0e3b3,0xb3b0e91e87b7bdb9,0x8355307b7b0db3,0x993c3cdb93c50057,0x7b0db0db05099db,0xb3b91e0db0db0509,0x89db835531e0db3,0xf7dbbbbb053cdb1e,0x3b73b7acdb77907d,0x8bbabb773e4df7bb,0xe075873553770ebb,0xfa86df7b897a5570,0xdf00350f9f8b315d,0xb0b4df3af4df7415,0x3b3990e77b37b3b3,0x7b3733b3b7b3b7b7,0xb7a733934b3115df,0x777b6db6a5670e7,0xc63c6db3b3b69607,0x964b77aa69373793,0x71e5707b0bbbb0e6,0x5bb5bbbb8b778b3b,0x3874b7370e0735,0xb0bbbb5574b77673,0xdf4b815df7767707,0xebb77bb3b7c5f296,0xb3377075df673772,0x5df80e7675005377,0xdf3e7bbbb7c4b791,0xebb0e72c2c4bc15,0x79770e070ebb4b,0xb2c0e74b77625df7,0x96df7ac799e73df4,0xfb35df05d4df3c8f,0xc1a6df0db8acb05d,0xcb87b8b0fc6d4df6,0x6df8840f840f88cb,0xb7d4df8cb880af4a,0x884b80ecbacb8cb4,0x87b0e866886d55df,0xdf4baa425dfa4b0e,0xfa88125df98a8ce4,0x8ac08080cbcbd94d,0xdf8cb88ac5a6df0e,0x80ecbacb8cb4b8d4,0x87b80086680e084b,0xf98a8de4df4baa0e,0xdf3cc2f0db88225d,0x7df892c5050059d4,0xe4df73ad4df3b680,0xbcc3df84ba778b95,0x5df09bd4df3c80d,0xf8b6dfdb0db06bfc,0x750cd4df3cac5a6d,0x4df7ee4dff05df00,0xf3b6df0a07df898f,0xdf201dfac1b6dfe5,0xe4df75d05df07dd4,0xdf0b07df89892c7f,0x5df50ed4df6c4b6,0x6df0c07df87b92ce,0x750fd4df3bac75b,0xdf899f4df7015df0,0x50df43f0d07dfe14,0x4dfd8f8b500e4dfd,0xb82b4dfacf4df70f,0xe07df7b35df0bbb,0x6b6df8f15df0e707,0xf7bb201df7bb783f,0xebb8bbabb771e4d,0xa5d05df787a7a0e7,0xc89a8fe4df0e7877,0xdf0ac0f96df049fa,0xfac8b6df1e8ac1a6,0x9f2e4df3d4df0e49,0x15df9966fc6bf5e4,0x4df725df905df00f,0x1f4dfc15df7b7b84,0x70e97b1e7bb0e9a8,0x798b7b4bbbbb7b0e,0xbaa80e7405df7b0e,0x990a6df90d0df997,0xf0d0df99c7f1e988,0xe0d0df90d0df4d4d,0xdf959d8f90d0df90,0xe9944df998b55a05,0x94df9df4df97b7b2,0xc0c889ad15df9ae,0x25df77aaf77dfadb,0xa3ba3bf3fcc6dfa7,0xa37370e0ca0e0c0e,0x25dfaa771ea6e4df,0xdfadc3dfaa8b0ea4,0x788cbcba92c2cec3,0xb8cba8804f1d6df7,0x5df4b0e80ecb4bc,0xbbbb2c4b77aa885,0x8b778b3b71e5708b,0x76355bb5bb4bbbbb,0xb78b0e5007580073,0x80db0cbcb1e57574,0xb3b85589f25df855,0x7cb58cbcb8cba8c,0x80e50080e5366370,0x35df5858aa884b7b,0xf2d9cb141df90e50,0xb7b989e25df8141d,0xb7b4b8cbcb86e597,0x1df0ccb141dfa4b7,0x87b85141df1e5a14,0xe5035df55a8a84b,0xacdb0db5e5a4b7ba,0xdbd13df705df07b0,0x70907df7db0bbbb7,0x3b7ac2e6df2e7db7,0x770ebb4b0ebb77bb,0x5570e07580073763,0x92f4df774b7335df,0xa0fdb770db03b3b9,0x3b3b71af5e6df377,0x73e32e3b373b3b77,0xa74b71e35005874b,0x3e3b3f4df7535df7,0xa0fdba3737a0fdb7,0xafa0f0f6dfdba0fa,0xa33b1e373b3b7db2,0x74b71e33e3ba1e3b,0x5e3605df7435df7a,0xbbbb304dfa635dfa,0x35df0e70707b77b0,0xb3b7c12dfaf6dfa8,0x3763770ebbabb77b,0x4df77a7650058337,0x5df9595990dbaa4f,0x97a5656f07df97c1,0x9550e0017df50bb0,0x305df05590e00ebb,0x93b71e072e0bb005,0x77b537630e00ebb7,0x5700bb0e0871e05,0x79793b70070e071e,0x879737630e00ebb,0x3b070e09797072e,0xb373b73b3b70034e,0x1e087971e30e03b3,0xe07b700bb0e0a733,0xebb97793b70074,0x7761e0879735530e,0xe0217df700bb0e09,0xbb7997793b71e076,0x2e0855737630e00e,0xf071e09797979707,0xdf00d01df2e05f4d,0xdf79979e072e0ff6,0xfd01dfbbd01dfd01,0xf04becbb4bbbd01d,0x979797971e0d01d,0xdf935df4b5f4df2e,0x34e03b6e04bf73,0xb3b33b7b7b3b3b7b,0x87b1e300aa330e03,0xdf853df7b7bc25df,0xb0082e06c4e08953,0xe08b6c6c3b7b7b4,0x557b36630087b87b,0x93b3b4b2e0577b7b,0x3b9937b908097b7b,0xb33b7b7b3b3b7b7b,0x7b325dfa7b3e30e3,0xe37b97b9aa23df7b,0xd3df3d3df7b677b1,0x7b06c94b3500585,0x3b7b7b6c7b6c1e59,0xbb44df7b55956c6c,0x8007366355b23df7,0xcb87bfcdb0db5005,0x88780907df8db0cb,0xcb4bac407df0e8db,0x70ecb8cba8cb3b8,0x588366387baa07,0x3870db03b3b89a85,0x83b3be7f507df8db,0x7b70e3b83b383b3b,0xe350053e387b3367,0xdb7dbbbbb3c898b0,0xcdbac8acdb82e7ac,0xcdb3bdb3b0e3cdba,0x83553dbdb07072e3,0xb0666c0e95005800,0xb7b4b7b4b9988707,0xb881e698b6c6c3b7,0x95005377b3366397,0x50507090db0bb09,0xb3b93b3c1e04b0db,0xdf98355353e053cd,0x5707b06c91e08863,0x6c7b6c55117df595,0x6655956c6c3b7b7b,0x7b8300355c23df7b,0xfc35df30038a63df,0xdfa65a07db59874d,0x4df00350517df7a0,0xfba14df8ea4df3ac,0xc4df50ef4df4b15f,0x3b3b3b4df3f94dfb,0x17df883341df4bdb,0x7334e3b33b3b3af7,0xf3a4b425dfa4b0e3,0xb4b8b8b0e363e64d,0xcbc0d3df4bfc3df4,0x7df0e8db3fb3b3bb,0xe3ba3b83b314f81,0x39c4dfa363a4b4b8,0x730eabca404df81e,0x3df868b9d64df568,0x8080067df80db01d,0xbcb8cba8cbcb81e0,0xa8a84b884b980c,0x66a6db61e08a508,0x6a0c0c6a6a6db606,0xcbcb0066aa6a3638,0x8558445df5580db0,0xb7cb5cb8cba8cb3b,0x35530034b8a4b877,0x3e3b558566335008,0xe1fdba3737e1fdb7,0xafe1f527dfdbe1fa,0xa33b1e373b3b7db4,0x74b71e33e3ba1e3b,0x5e36f4df7d45df7a,0xbdb9504dfae45dfa,0xb3b93b4b0e94b3e7,0x55399807b093c3cd,0x58a0df500507903,0xe373b3b77e038e05,0x1e03b0a3b3ba33b1,0xae01e31e0a7971e3,0x1e31e3b7e033e03b,0x31e03b0a3b3ba33b,0x23df36f9d15dfa1e,0xd2e032e01e31e0a1,0x66ddbb66dd3e070d,0xb003535976708b3b,0x3df681e06183df64,0xa6a5e0600c2e065b,0x6800a767a600ca66,0x77b4f6a2e0533500,0x6b4f6637df665050,0xb4fb4f3b66b4fbb6,0x77aa37374e4df767,0x6283df66f35df4b6,0xdf66366ecf6f45df,0xdf6500535d3df3d3,0xf0e50500e5055861,0xf53b66861df6861d,0xf6557b7678b6861d,0xcb5005300355383d,0x7fd37df80db077cb,0xb0ecb88cb3b8cbaf,0x70e636377837b3a4,0xdf5050660c650057,0xa60c0ca66a6a6247,0x57338a66866a363,0x500e5055071df650,0x71df55347df5650,0x71df53b66071df6,0xe4df525df03037b6,0x3df6855483df6557,0x1df5955df50056eb,0xd3df64b73aa3a634,0xe66c662d3df68b93,0xc6c7b692e6847df1,0xe67b98bcb666c66,0x2d3df690e64b60ea,0xbcb69698b95d3df6,0xdf680809d8db088c,0xcba08f947df86c55,0xcbcb8cbcb88cb3b8,0x68736384b7b83737,0x85580e085668ba6a,0xf2d6cb701df68b89,0x5df6886967b6701d,0x968044df6b47dfb5,0x7b7b4b918f6d47df,0xa701df66701dfa4b,0xf99701df8b8cbcb8,0x84b7b8a66a8b701d,0x6a68ba6a687b97b9,0x44df8b8e55df988b,0xe907b03897b3b3b1,0x3b7b7b3b3b33b7b0,0xb92e387b87b1e30e,0x5677b7bd55df87,0x4b907b08897b6c95,0xb7b4b6c6c4b7b0e9,0x87b87b88aa98b3b7,0x5077b7b007b7363,0x650605750770c650,0xc0ca66a6a6f47df6,0x66a6686773730e70,0x3b50056363d55df8,0x7b55907b03597b3b,0x3b53b7b7b3b3b33b,0x74df3303055aa1e3,0xf6500581c3df7b8a,0xe50500e5055581d,0x53b66581df6581df,0xb559625df3030779,0x500563c3df685564,0x7b335df725df08db,0x54b4d3dfc55df636,0xe05050cb1e0db6db,0x5a00590cbcb5cba0,0xcb005834df051e0,0x8cba1e081e058008,0x877b70cbcb88cb3b,0x5e0303b6e0a86363,0x703b3b883b3b83b3,0xe070cb8e03e3877b,0x8bcb88cb3b8cba3,0x6e063630077857b5,0xa5e0957df80080cb,0x570cbcb88cb3b8cb,0x4e0a863630087b57,0x9d80080cb081e08,0xcbcb88cb3b8cba5e,0x6653534b8877b70,0xc3e070ec081e086e,0xb3b8b3b4bec4bece,0x63634b0857b57708,0x3ba3b35e0303b6e0,0xe3a77b703ba3b3ba,0xdb077ecec5e0303,0xc4becec5af557df8,0x7a7ecec3bec3b4be,0x636366a837b34b3a,0x52e0db0db500577,0xdb0504b08b0db0db,0xb3b1e3cdb1e05080,0x53537b77b7053bd,0xdf55eb0dfeb0df7e,0xf5580db0145df765,0x53beb0df3b2eeb0d,0x7223dfe15dfeb0df,0xf7b77b235df135df,0x66045dfbe4dfae4d,0xdf030045df3b74df,0x4b4b030031e504b4,0x6dba0a6707b0fc7b,0xadb37b3b3b30563,0x3b3922df267dfa07,0xa7b3b3ba3b3ba3ba,0xa933a3e3a1e3a767,0x5df95502f02f5005,0x55db0db0245df986,0xb02f6c02f6c0e02f,0xf025df02f53b02f3,0x7bf8f7ba25df925d,0xdf070925df78e4df,0xdfa65dfe35df0005,0x63745df3974df083,0x4e5394df294df63,0xa07b0adb373b3b50,0x3ba3b3c22df967df,0xe3877b0e73b3ba3b,0xb09977992d950055,0x3b93b4b2d2d0e907,0x776363807b07792d,0x7b05597b6c95005,0xb7b4b6c6c4b7b559,0x63631e588aa953b7,0x55ec9500559707b0,0x3b4becec55909099,0x7b090974b7953b9,0xaa5002e563635998,0x7b97b7bdb9376363,0x8b3b7b7b6c6cdb99,0x57bfc53531e7b9,0xe50500e50550c65,0x8a7676a0c5a66a6a,0x3b50055a30301e56,0xb355a0db0adb353b,0xdfa3b5a3b3baa3b3,0x3030a0e3a77b7523,0xdbdb5000e51e3a30,0xad67df600a65050,0x5df935dfe22df60,0x50666c6500305631,0x6615df66c66c6950,0x64b60ea98b3b63b6,0x55d3df63d3df0e,0x7e073e0201df2e05,0xdf0cbb201dfa7997,0x201df08cbbb8a201,0xa83e08797a7971e0,0x3b7e033e03bae08a,0xb083b3b833b1e31e,0x4b9125df81e31e03,0xfce01e31e08623df,0x67df0083e0961d,0xcb961dfa4b994b6e,0xf08cbcb8a961df0c,0x5df8a4b9a1e0961d,0xa81e08723df4b922,0x60a1e6dbdb67e08a,0xf3c3c63c6db6db60,0x300e63db36835d,0x902f2d96c02f9003,0xf9965df90e597b7b,0xf6c7b7b6c3e5945d,0xf6c02f02f6c02f02,0x502f1e56c02f6c02,0xdf7ba44df7b715df,0xf7bf8f7ba25df025,0x45df645df1e5205d,0x194df803dfb65df8,0x99706fe05e5494df,0xcbb4b8b8b66dd8b7,0x79797671e08b04be,0x4f65e068b64b1e09,0xd35df7b4fb4f6bbb,0xdfe65df656650e76,0x75df6345df4b6575,0x55dff22df6677df2,0xf66b4fb4f7bbbb70,0xfb4f4becbb4bbbb4,0xf767bbb4fb4fbbb4,0xf4b74bb25df74e4d,0x7f4df7375df79e4d,0x3df6d3df6f35df4b,0xb6e52df6d65df67d,0xe3b604df4b475df4,0xa9dba37b397b7b93,0x3b9032df9b77df99,0xb3ba33b1e33b7b7b,0xb325dfa1e33e3ba3,0x97b9a9d3df8d3df7,0xa9a1e3c74df2e37b,0xdb6060667b6db68b,0x98b66c6db3b7b696,0xdb66aa300303637b,0x67df1e03b3b0e696,0x3b0e05003203df1,0x3200775df503b0,0x50e0f14df00a003,0x22464df3e3b23f0e,0xf975dfa3300675df,0xb875df00e50a103d,0xb0a3b3ba1e33b223,0x2d23df2a1e300e53,0x550300e301e30520,0x27750a05a508b9b0,0xaa75dfa9b3ba3ba2,0x236632a9b29ba2eb,0xe2a22a1e20e0a0e,0xa685050333b622aa,0x360e3262a3b0ba66,0x49b1b1b0b2002336,0x300312213003422,0x228b9b9b20b9b055,0xb1ba0e20b7c4df8b,0x28e31313341145b1,0x5b135b5b30550200,0x31e1311380e5b15b,0xb3a85df310e310e,0x5df19c4df8338833,0x2df86181704df178,0xb3ba66a61e3133f9,0x60e313a161363b63,0x3ba5ba650f2e6a6a,0x85dfa1e31a185df1,0x3b5b16886285dfa5,0x5b3b3b5b3b3b1e31,0x85df11e363b883b6,0x867e36181085df16,0xe3110a2df686c1df,0x180e5ba2b2ba2b11,0x2b82ba2ba2b1333e,0x33e15ba5ba0b82b8,0x5e11e80ba985dfa3,0x802fe11e85b83e5b,0xe5b6af2e81a2df2e,0x1e85b81e11e31e13,0x135b1e35e13e31e1,0x801e31e11e315b1e,0x31e11e5b00bc1e,0xc2e83385b3310013,0x1e12e5b15b386afb,0xe8088ccbcb1e11e3,0xb28cb81ecb8cb9b2,0x6afbc80e5884b824,0x5b5b0e80e1c880b8,0xb10b8a20b210b30b,0xe31e185ba5b5ba5,0xe11e5b85581e3131,0xc1e8033100130031,0x33e183e5b15b3008,0x2df0e5881e186e31,0xffb30530306af833,0x342243b1b1b0bb5,0xb030300e3100130,0xe3b0b0b3b000b0e5,0x60b0b3e30bc85df0,0x113ab1b1beb60b0b,0x3010331100130033,0xbabebab1abab0550,0x4b11ac4df4b114ba,0x2df1e85df13010eb,0x341145b1b1b5b3a,0x5503010331300330,0xdf1e181e5b15b5b0,0x8118bc4df889cf85,0xdb0df3c2a2df89c8,0x564dfdb0dfdb3cdb,0x414df003e5db8b8b,0xb8bdd50fd0e055db,0xdf3c3cdb0dfdb3c8,0xcdb0dfdb0dfdbdb0,0x553cdb0dfdb0df3,0xc44df8bdb5db0df0,0x8bf23df8b095df8b,0x95dfdb550295df05,0x395df05d74dfdb1,0x4b2e0890051e00e5,0x66300ab5b5b90e05,0xbab02e1695df1913,0xb611e00e10abab1a,0x6313b69606033163,0xe31330e3b15b663b,0x91bd3df162e13110,0x86060160e3686600,0xe15b5ba66a5b1636,0xa1411df331310e33,0xe1ae033e082e0600,0x5b015b1e135b1e31,0x3e31e03e11e31e0,0x1bda0df1ba41ba5e,0x5dfa1aa11b1b441b,0x5dfbba0e7aaeba2d,0xe1bbb1e1ba1b1b3c,0xb4a2dfbb1ea5baa1,0xb8c5dfa41b1b41be,0x115b5b29f5beb1ae,0xfbbeb0e7ebeb1b1b,0xb1bf5feb0e1b2c5d,0xeb583df5b3e1bbb1,0xec4dfbbeb0ca95df,0xebebbbbbebeb1e5b,0x2e1bf5f1b5a2dfbb,0xf5b5b0ceb995dfeb,0xebbbbbeb0e5bb95d,0xe5b0cfe1b895dfbb,0xc4df2ebb5b683df1,0xebb71b1b1e71e5bd,0xbb85b5b8bba34df1,0xb71b1b7bb832df1e,0x1b73e1b81b1b81e1,0xb81b71b7871b71b7,0xe95df0c8783df0e5,0xb41e1b5b85b84d0c,0xba9ba1e10e4a71e1,0x144a41c5df7a2e7e,0x41e1b9b7a7a16b44,0x14e4a471e1b10e1b,0xba3d5dfa192f1a0e,0xe4a4fb5df7a2e7e,0xa71a0e1f95df0e41,0xe1b6a2df710a5df,0xb8b5df4eb71e1b14,0xeb74411ab5df1ebe,0x4a5dfeb414f95df4,0x7883df13a5df72e4,0xe1beb711eb1fc4df,0x9c5dfa46b70e1b42,0x41e1ad5df16b1a6b,0x46b4eb5df76b2e74,0xf7983df170e46b41,0x1b11e1beb7110d4d,0x1aebac5dfa1e473e,0x5df7eb2e7442e1eb,0xa5dfaa83df13e4bb,0xdfeb112d4df7ebae,0xa2df7eb2e71e1fa5,0xb1e11e1b1e43e1b7,0xa5dfa1e41e71b711,0xe70e1fa5df11aebd,0x83df1e1be4ca5df2,0x1b71e11d4df2e71b,0x11b1e11e1b1e41e7,0x7c34df1e71e43e1b,0x5dfce477af1e71e1,0xb5dfa1c83df1e13a,0x3b0e12b5df11eba1,0x4d5df4ea5df6d5df,0x1b5dfee0df0b5df4,0x24df16b5df5a5df4,0xe183e5b115b05f72,0xfa5dfeb0e10a5df0,0xdf2b5df80e19b9b1,0x8a5df0e1eb1e19b5,0xf8aaeb6b5df9a5df,0x8a2df8eb88114d4d,0x471e1b11b1b6b41b,0xe4142a5df1a5df4a,0x3df1cd3df11a7a13,0x2df719b5dfebebdd,0x83e5ba1e5ba5e19a,0x9e192f00fe11e85b,0xf3e80a4dfa4c5dfa,0xc1baaa2df3e87d4d,0xea46b40e0ceb1b0,0xfcca0e7aaeba1aa1,0xebeb1eaeb0eaa75d,0x1a71a0e15e476e1b,0xba4d5dfa192f1a1e,0xa2df7c34df7a2e7e,0x4a4a0e474e1b41bb,0x1ad4df7f83df1441,0xb6beb1ed3df16b1e,0xb1b5b1ba9b2e76b9,0xa80e1a0e141480e5,0x78eba5d5dfa92fa1,0xeb3e476e1b26f887,0x393df1eb3e44a5df,0xa4d5dfaeba6d5dfa,0x2e7445e1dd4df7eb,0xaf7eb2e7fa2df7eb,0xf16b46b0e474e1b7,0xed4df7eba6ba493d,0xa95df1e7eb7443e1,0xb32f1bd95dff32df,0xb5df4ee0dfe95df1,0xa5df6a5df6b46b4d,0xbaeba593df4c5df7,0x5dffd4dfee0df0ee,0xdf1bc5df1804df8d,0xdf424df324df15d5,0xfee0dfee0dfaa524,0xee0dfccee0dfda2d,0x5b15b33fcc97f0e7,0x141e185b1b5b1b0e,0xf1ba5dfaa5df1414,0xfa1a4df8d5df693d,0xe4df86b4dfa5d5d,0xdf881181eb1eb0e1,0x1e487780b2df8ea2,0xe71b73e1b1e11e1b,0xf1e11e44a5dfae41,0xe7eba7d5dfa1793d,0x42df2e75e11e4df2,0xb73e1b1e11e31e45,0x5e1be39e41e31e71,0xb00a1e701b2df2e7,0x1b900a1e10e461e1,0x4640e1b11b497a77,0xe421b21b27b4414,0x40022772020021e1,0x79772e4671b1b21b,0x24e4df34674470e2,0x67df9db0e93c93c9,0xe590e095507df92,0x93c98b93c5590e07,0x99e74dfdb1e9db1e,0x21b2997b97b7998b,0x72090021e10e421b,0x442470e1b2400227,0x491e1b977a772441,0x91e7020021e10e,0x977113e49471e1b4,0x1100b1b1ba790e7,0x550300313313003,0xba5ba2211aa4b992,0x82a0b23e121a11a5,0x1e5b1dd6df8a0e58,0x6df0b8a81e1a0e18,0xf5df406df70b1214,0xf95df6e5df7e5df0,0x46df31fd5df0e5df,0xe5df3ee5df054233,0x20466df3ae5df71c,0xf456df52a956df24,0xe5df8e5df713fe5d,0x2aa46df22b2df714,0xe5771e14e4a41e1b,0xe5df1b1b356df7a0,0xb43e5df714e5dfa5,0xa771144a471b1b11,0xe4a41e1b00a1e707,0x7a1e71beb00a1e14,0x44a40e1b11b48af7,0xa2291211fd5df441,0x5df14e5df0a5df98,0x3200243b2dfa1e,0xdf7eb340e5df4072,0x305eb00348af74b2,0x5df40520032011eb,0x41e1b88f7b4df32e,0x1e70eb0021e14e4a,0x44a471e1b11b400a,0xa77eba110e5df441,0x1a5df6b21742df77,0x143f5df7b27f5df2,0xf110e421b1bfd3df,0xf41b4422c1f1fd3d,0xf4144a71e1b12a5d,0x5df72e49f5df8f5d,0xf715f5df7a77a14f,0x434433241e1b6b2d,0x5502002321213134,0xe42471b1b21b1240,0x5e4df777c1244212,0x23244331b1b22127,0xc440e6b26b6b26b3,0x127b6e4df7b7b7c7,0x2e27b22126f5df,0xf5dfab2002c0b0e1,0xb4b90bab220e122c,0xb8cb83b808902194,0x78cb99000e836637,0xaa98bcba7b4b9988,0x2bcb83b87b987b88,0xb00808908836632b,0x92b8aa9cbcb994b0,0xca3ba99870b0b2b,0xa905005aa36639a,0x99a91ea0c998b90c,0xf0e9dd93c0e987aa,0x95005c2f9db9247d,0x4df99dd98b9dd900,0x5df1e9033df0e9d4,0x441e199878b0e9bf,0xef5df11444b3eaba,0xb122119e4df4b1ea,0xb222c2e27b2df4b4,0x220b0b220e6b21e6,0x12b2b7b7e4df7b7b,0xe2cf5df064df7b4,0xb9929ab1b1b441e1,0x2211994b92211444,0x90e299]) Qo QH QJ rfl (by decide+kernel)
def R2:=[Ax::A::KN,0x3300f3f03300f3f0::Iq,Cp::A::Js,Cp::IW,0x3330fff03330fff0::Iq,Ac::Ae::A::I3,Ac::Av::Jh,Ac::K7,Ac::Po,Ac::NK,Ac::M2,Ac::A::I::U::Jg,[Ac,A,I,C,AK,F,D,G],Ac::A::I::I2,Ac::A::I::I3,Ac::Jq,Ac::Ow,Ac::A::Aw::I3,Ac::A::Aw::Ok,Ac::M9,Ac::Li,Ac::A::E::AG::I3,Ac::IV,Ac::A::Lu,Ac::Ld,[Ac,A,E,C,F,BI,G],LV,Ac::JI,Ac::Jy,Ac::A::I2,C7::Jw,Fo::Jy,AL::P7,AL::JT,AL::Jk,AL::Qh,AL::IA,AL::Jz,Ae::A::At::ID,Ae::A::At::Ip,Ae::A::BZ::ID,Ae::A::BZ::Ip,Ae::A::I::ID,Ae::JT,Ae::M1,PE,Ae::Kr,Ae::Lh,Ae::IA,Ae::A::U::ID,Ae::PT,Ae::A::AG::Ip,Ae::A::C::BE::L3,Ae::A::PW,[Ae,A,C,AQ,F,K,G],Ae::A::KN,Ae::A::JW,KL,[Ae,A,C,Af,D,K,G],Ml,DT::IA,DT::A::JW,DT::IW,0x333333ff00000000::Mj,GT::IF,Fp::Iz,0x333f333f00000000::Iz,CQ::IN,CQ::IW,GU::Iq,Eq::Jq,Bx::Iq,Aj::Av::Is,Aj::K7,Aj::A::I::B3::I1,[Aj,A,I,E,C,Cx,F,G],Aj::A::I::IR,Aj::M2,[Aj,A,I,C,Y,F,G],Aj::A::Lu,[Aj,A,E,C,AK,F,G],[Aj,A,E,C,F,S,G],Aj::JI,Er::Iq,Bc::JB,Bc::Jc,Bc::Iq,Av::M4,Av::P2,Av::LR,Av::A::Bh::Ir,Av::J1,Av::A::Kk,Av::JU,Av::Iz,Av::J7,Bu::Iq,Bu::Kp,Bu::M3,NC,BK::Jc,BK::M3,Fq::Iq,Fr::Iq,Fs::NK,Ft::Iq,NF,CR::JC,CR::Iq,Ca::JU,Ca::Iz,DX::IC,Fy::Od,Fy::IC,0xaaaa22aaaaaa22aa::IC,0xaaaa2a2aaaaa2a2a::IC,FA::IC,0xaaaaaa88aaaaaa88::IC,A::At::0xc0c0ffff00000000::It,A::At::0xc0c0ffffc0c0c0c0::It,A::At::JO,A::At::JD,A::At::I5,A::At::Kc,A::At::KD,A::At::JE,A::At::Mm,A::At::Iw,A::At::Ky,A::At::JF,A::At::E::IJ,[A,At,E,F,S,D,N,G],A::At::Mq,A::At::Qk,A::CT::Mk,A::CT::Iw,A::BZ::Oe,A::Ey::E::IY,A::Hq::Kc,A::Bm::K3,A::Bm::IB,A::Bm::IL,A::CI::I::Iu,A::CI::Oe,A::CI::E::JA,A::FC::IC,A::Hr::K3,A::I::B3::It,A::I::B0::It,A::I::Bq::Iy,A::I::Aw::Jf,A::I::JO,A::I::E::PU,A::I::E::Ny,A::I::E::Lm,A::I::Kq,A::I::Np,A::I::E::Dx::Jg,A::I::E::AG::Jf,A::I::E::NG,A::I::JD,A::I::I5,A::I::Kc,A::I::KD,[A,I,E,C,Cx,F,D,G],[A,I,E,C,AK,D,K,G],A::I::MM,A::I::JE,A::I::Mm,A::I::I0,A::I::JH,A::I::L2,A::I::Iw,[A,I,E,C,F,D,F0,G],[A,I,E,C,F,D,Eb,G],A::I::Ky,[A,I,E,C,F,W,N,G],[A,I,E,C,F,W,Eb,G],A::I::JF,A::I::K9,A::I::E::IJ,[A,I,E,C,BH,D,G],[A,I,E,C,S,D,K,G],A::I::PD,[A,I,E,C,D,AI,G],[A,I,E,C,W,K,G],[A,I,E,C,Al,K,G],A::I::Mv,A::I::E::OI,A::I::Mw,A::I::MA,A::I::KJ,A::I::U::JJ,A::I::PV,A::I::N7,A::I::Mq,A::I::C::DB::IZ,A::I::OD,[A,I,C,Y,F,D,W,G],A::I::C::Y::JA,A::I::Qk,A::I::PR,[A,I,C,Y,D,K,G],A::I::Ov,A::I::KN,[A,I,C,F,AY,D,N,G],A::I::OE,PK,A::DY::K3,A::FD::K3,A::EA::Iu,A::Hv::IC,[A,BA,E,C,HX,D,G],A::BA::E::KB,A::BA::J3,A::Cb::Mm,A::Cb::Js,A::Cb::Ip,A::Ah::I0,A::Ah::JH,A::Ah::K3,A::Ah::MA,A::Ah::IB,[A,Ah,C,F,CW,D,G],A::Ah::C::Nn,A::Ah::JW,[A,Ah,C,F,D,AP,G],OB,A::Ah::IL,A::Ah::Iy,A::Ah::ID,Jq,A::Bd::K3,A::Bd::Ky,A::Bd::IB,A::Bd::OE,A::0xccc0fff0ccc0fff0::IC,A::Bh::I0,A::Bh::I2,A::DZ::Iw,[A,Cr,E,C,F,B6,D,G],A::Cr::L2,A::Bq::Lk,A::Bq::IB,A::Aw::E::AG::Ip,A::Aw::AG::Ip,A::Aw::C::HZ::IZ,A::Aw::IB,A::Aw::JW,Kr,A::Aw::I2,A::0xcccccc0ccccccc0c::Ip,A::Hy::JW,A::Hy::Ip,[A,E,Cd,C,De,F,D,G],[A,E,Cd,C,F,B6,D,G]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uj:LevelN true Ql 7 R2:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 8039 [0x2b6b12b2c2b12c11,0xb594df2b2b10e6b2,0x2412b121218e4df7,0x311302209b1b1ba2,0xb992055010014004,0xb2b9b42b2e2aa2a8,0x2b8b9b9b26b2b2b9,0xdf2b2bff5df084df,0xb2b1e2ae4df8b8b4,0x8b0e22b7b2b91e28,0x26b2b2b2e6b04fe2,0x2bff5df3e6b26b1e,0xdf2e7b1e2f74df2b,0xe22b7b2b7b1e2be4,0x311301100b1b1ba3,0x990b055020024334,0xf9b2000b0baa114b,0x1926df12212636d,0xb0040112210e0201,0xb1beb70208b8b009,0xdf1ebebb66df4eb1,0x4df74771b4411c66,0x1bf21df41b4eb7d3,0x6df40e1b143a5df4,0x40e04414fd5df400,0x701191993df12ceb,0x1a66a001e1b1e070,0x70041e1076df17b,0xb1b141b1b40e071e,0x40414147b47b401,0x1b1b7b0e02c0011e,0xb2cfb12c7b2c7b6c,0xf21df01fe0402c17,0xbf21df11bf21df1b,0x11e02c01f21dfab1,0xe070702c6e01fbfb,0xf17b13663001e1b1,0xe050070041e1586d,0x41447b01e1b40070,0x12f67df12ab211e0,0x96df90e2112da6df,0x120e14b99ab20e1e,0xfabab94b1221121,0x6df111c6df110f11,0xb0e110f4b1110fcb,0x6df910b6e14b3ea,0xb4bce4df4b4b1e17,0xf22d6df5d6df10f4,0xdf016df0d1df8c6d,0xb1bd34df70b11006,0xdf1ebeb2c6df4eb1,0xdf41b4eb744113d6,0xe1b144a5df41b781,0x140e5df4016df471,0x93df10044dc74024,0xbeb71191fe4df7a,0xe10b0b3c6df10bab,0xab0bab0b0e10b0b0,0xb10b00110220e14b,0xb1e1b10b210f4df4,0xf10b130bce6df340,0xf70b2e7441e17f6d,0x71e01471e1b17e6d,0xb1b1b0b7113f4df,0x74411bf6df10b664,0x440e01470e1b0b,0xb0b7114f4df70b1,0xe10b10b107df00ab,0xb01b00ab0e00b001,0x806df0e01002e14,0x1b22e0104b9b4df0,0x2c22c20e01b1b21b,0x2c0277000e12c11,0xe71b01e11e1b1e4,0xe701e1400e405e40,0xf37df01105f4df00,0x47df3085df168a63,0x71127df3327df320,0x216f4df0520307df,0x6005806df0ad27df,0x7df496df263f86df,0x3a60227f4df67173,0x5114671057dfa26,0xb83663002d0b3b0b,0x6df80b2be67df2b0,0xb1e0867df00b0ed,0xb000b0b00bfb00,0xf06df000b0050e,0x9001e1916600ab9,0x4b1e04114b00ab0e,0x50e09d0df2e510e0,0x2dcf6df8e5347df5,0x9d0df8d9d0df8d99,0x8d9d0df8d9d0df8d,0xd0df009d0df9d0df,0xf9e44df9106df8d9,0x9133df9606df206d,0xdfa06df9009bf5df,0x5184dfb93dfe06,0x1b2514df00c06df5,0x121a2447df2001b2,0xe07020041e1177df,0x1424247001b42241,0xb90010074e040414,0x139547df300ab5b5,0x809002e1277df19,0x1706df114b00ab1e,0x1b20010e04b1e041,0x122c0b12c22c29b2,0x81df0e0dc0e0402c,0x10b1b11b781df1b7,0xc3e010b0b10dc5e0,0xdf500dd93c9ee0d,0x377df767df9959c8,0x509cd6dfbd6df99,0x9db0dd08b3c9092e,0x8b1e0991e09116df,0x5b5b900614df07b0,0xf19139547df300ab,0x11e0809002e1277d,0x316df0e194b00ab9,0xf40010e04b3e00e1,0x4df716df91e06a5d,0x6df26b2802df7b62,0x6b2244222b222c0d,0x6b6b7a5df5a5df0e,0xe0816df22660e6b2,0x16df00516df7b020,0xb9f4df7b7bc93df6,0x2047df32e2916df7,0xfbbf290f81617df3,0x2567df107b20616d,0xff53df2081257df4,0x8122b1607b20716d,0x2125009b22c16df6,0x9b29b0e020e0112,0x2916df2f44df28b0,0x120402008b2e02,0x6b28b2df08b226df,0x6b6b16b6b1122612,0xb102002e1210e6b2,0x22af4df7b00117b7,0xb226df00120d86df,0xb2dfab4df426df08,0xe86df2e86df26b29,0xb1220e6b23e6b1e2,0x6df1e7b0200112b2,0x12b22bf4df7b0032,0x2108b220aa5df9b4,0x26c6df126b2ab2df,0xb6b16b144122c121,0xb216b6b11ba5df16,0x12e5df1836df10e6,0x117b7b102210e01e,0x7b1d93df726df100,0x27b17b12121cf4df,0x10e27c6df2b29b0e,0x96b9b928a5df9b1e,0xf2998b2e2928b96b,0x1198bbb4df99526d,0x297b7b9bb2df90e2,0x1e2113e22c226b2e,0x21e6b19a5df0e6b1,0x1626df13e6b26b1e,0x1221826df211e5df,0xb1e2026df7b17b7b,0xab21b4e2df4df2e7,0x24d86df2207df200,0x96b15e04014112c1,0x1e121191914b0021,0x4b22e07b010012e0,0x27df321398f4e010,0xb0526df2121a8c3e,0x1726dfa22b22b007,0xdf08be85df201212,0xb26df12536df1eb2,0x1eab1abab1ab6b11,0x102210e01e12b14b,0xe1c26df00117b7b,0x2df4b4bef4df4b4b,0xf136df12736df2db,0xdf526df036df426d,0x31df6b831df6b831,0x2e0122100dc000e8,0xb1e07b0dc002a4df,0xe0dc02a4df0e02b2,0x136df207df7c6df2,0xf100736df02db4df,0xf2e86df1e26bfb2d,0x3e6b6c6df0e2e86d,0xb1ff4df7b220e6b2,0x2207b7b0100212b2,0x6df4b00abab10121,0x934df010e04b193,0x12c122120e010e01,0xb2b2b6b6b2b2b6b1,0xf2b2bb26df0e6b26,0x4df2b2bd26df284d,0x2b7b3e2005df7b69,0x2207b2b010022b7b,0xa26df22b2726df2b,0x1df0b6b2b2b881df,0xb1c26dffb881df88,0xb2b2b105dffb0e12,0xb0b07b2b020022bf,0xe6b5e0210e215e20,0x106b5e02012b2b11,0x2b2ee07b3e012b2b,0xb2b2b9b922c2b0e2,0xf2b2b036df298b96,0x2b1e22b2298bcb4d,0x2b7b2b90c2df90e2,0x2b2b2e6b5e22c7e2,0x26df3e6b26b1e26b,0xe7b1e2794df2b2be,0xb7b2b7b1e2205df2,0xb2a36df422b13e22,0xca1dfa36df22b222,0xfb6ca1df0b6b2b2b,0x22b2b662b60e2b6,0x5e09e260b062b020,0x206b2b2b6b6b666b,0x62b2bb36df06b5e0,0x400704fe07b3e0,0xb01e11e1b1e4ce07,0x1e1043e05e41e01,0x11e244001e21b25e,0x1e11e1b1e402201e,0xe104405e400e51b0,0x60110305df00e501,0x1b66ab685050664b,0x261e160e1414ab0b,0x64b70701e64b6200,0xfb11414abab1b66a,0xe41e1600a61e1611,0x1b1e21e1b1e49e11,0x2e72e2ae41e71b72,0x5e1447e13e2405df,0xb1b5b21e11b5b1ba,0xf21e188775b825b5,0x505df878782ad36d,0xba1c2df8287286e1,0x110e30e12b35b1b1,0x5b10550200243343,0xa8110b1e1a81e5b1,0xdf340b1e1b2c2df8,0x18f6df10b130bce6,0x13e6df70b2e7441e,0xdf70e40b41471e1b,0x1e711605df70be36,0xb3471df1b1b0b0b,0xb2b0b13220e30b00,0xb0e50b04004110b2,0x71df0b0b471df000,0xf0bf36dffb471df4,0xdf0bfbfb1e0b046d,0xe71e0b805dffb384,0xfa42c1e43e1b82f2,0xe1d46df11aebb46d,0x4df1e71e41e71b70,0x1e1b41b1e41e17e3,0x3e4e46df4411b1e1,0xe701e93df1e11e41,0xeb0441e1b00eb1,0x1b440e10091a66a4,0x782feb2e7f34df77,0x5e41448b2e1b11b4,0xc46dfaf93df12ceb,0xb21e1d46df911eba,0x2996df80e2720729,0x7ca5df79b9b79b72,0xb70e5779b8278b9b,0x5df7256df72782f8,0x272444df8b70e23e,0xdf747df0a3df8272,0xfb56dfda5df9bea6,0xa46df4a56df45e5d,0x7724df1242b46df5,0xf4ea5df9b90444df,0xc46df5a46df4a56d,0x25b2e3f7724df124,0xe2112ea6df120e1,0xf15b9b15b1996df8,0xf0e180e5b211fa5d,0x5511214e5df1756d,0xaa221e12d46df811,0x212e2421b2a05df8,0x1b1b121b449b41b2,0xe46df70e41424a47,0xe3df12117a77a144,0x6df211671a203a60,0x7756dff34df52aa5,0x2ab56df1b1b3c2df,0xdf71756dfa2a56df,0x5e471b1b11e1b256,0x711a1e17a771a0e1,0xb5b5be34df7a0e57,0x5b10b8a20b210ba0,0xe141485b1b5b1ba,0x21b28558a1a80e1a,0x2747df240020441b,0x227720440e10021a,0xe4144273e1b12400,0xbaa56dfa1a3df125,0x770e12211d05df7e,0x41e1b82f7eb0e5,0xe40e1002136634,0x71b1b21b10550404,0xdf21e05df70b11e4,0x7463f12402211c56,0xf566df0b5dfacfac,0xdf166dfcc0dfa46d,0xfcc0dfa905402266,0x4acf1b1bacfa02d,0x4a46df1001322340,0xdf0e5cc0df040a04,0xf866df5eacf00366,0x15dfcc0df9aa054d,0xdf9766df9666df90,0x2dfcc0dfcc0df904,0x5d1dfac75cc0df4c,0xdf004c46df01b5df,0x824df19516df4166,0x1138f90e8981885b,0xf112e5b12b5df15b,0xb91d46df91e1e66d,0x9026df90e191e198,0xaf7a74771b11aaeb,0x11b1b447d1df41b9,0xf5df3f5df4a40e1b,0x144e46df8b0e4144,0xeb2e3df11e3df11a,0x1b1e4ee043e019eb,0x405e41e011b1e11e,0x1e07a000c6e01e10,0xeb0ca1b0c1ba0e0a,0x76dfaa11e0a47b40,0x761e7661e0611aa1,0x1b661b6770605770,0x144006df6e40e1b1,0x6df600a1162e160e,0xb6770706747761e6,0xe40e1b11b661b41,0xf161e1447b414646,0x701e686600913e3d,0x5b5b1b66a5b16870,0x61e1611fb1141411,0xe072e0600a1411df,0xb1e11e1b1e4ae073,0xe13e05e41e01b011,0xe34347e31e1b5e01,0x4224055020021e10,0x343371b1b231b1b3,0x2424242414140e34,0xf733773323231313,0xe133441e1b22115d,0x1e21e11e41e71e21,0x25e19e41e71b721b,0x63110e34331b1b3e,0x33436b66b21b226b,0xdf4e3df22376df12,0xb3b0e27261e215e3,0xdf476df11e33b1b1,0x2052df676df21603,0x3b213b1b11e36776,0x363b773b623b3b1b,0x72617121776df1be,0x12035c2df627c1df,0x11be9f7924df1200,0x34e3b0e3696df133,0xf4b4b16e3df11e34,0x341143b1b1ba6c2d,0x3b33b1055020025e,0xf4b0e3d76df1e32e,0x4004ab1b1bab7c2d,0x4311219c3362b3,0x19c114b2eab05504,0xf4b4b12a3df114b1,0xeb1e709c4b4b215d,0xe1300340041e1b00,0xb47eb0e73371b331,0x1133440e340e1b31,0x31e1300330031e1b,0x1b1b21b1b0550300,0xf92211315df71e47,0x8f0dfdb9db8f0d,0x1e05db9db93e597b,0x8f0dfdb6c7b7b6c5,0x8f0dfdb8f0df3c6c,0xdf00556c8f0df6c,0xdf7b154df7bdb58f,0x50057b233df7b086,0x5484dfdb186dfdb,0x226df13010500550,0x41ab1b1babac2df,0x31133003400226df,0xf4b3eab105503003,0x4b415df4b0e1286d,0x768c2df4b9c2df4b,0x341b6770700e3747,0x40e34330e1b661b6,0xf161e16313437b41,0xe363b6600917e3d,0x3b1b66a6364b7070,0xa331310e314143b,0x1b1e11b661b1e460,0xdf1e1de41e71b73e,0x515df2e76a6a13a3,0x2bb41dfb1f2e75e1,0x60e2b622b2ab6b2b,0xb620b2b22b2b662b,0x6b666b1e260b2b62,0x6b6b61e26b2b2b6b,0x661e262b2babde26,0xb2b61e2615df667b,0x1e11e1b1e43e22b7,0xe15e05e4075e01b0,0xe11e31e4ee073e01,0x1e41e3075e01b01,0x1e3bee033e01e35e,0xb5e03b0a2b2ba1e3,0xf2b2b786dfa1e303,0x32e01e35e0a333d,0x2b2b2e6b1e2ee030,0xbab5e05e25e0206b,0x9b7ee07b3e0ab2b2,0x9b29b9b278b9b79b,0x70b70e270070e570,0xb271e21c8b20024b,0xb8b78bbb7bbbb724,0x8b0e708b7bbebbbb,0x71c8b57eb54b74b7,0x76b6b74b4b778b0e,0xe570276b21e6b27,0xe20024b70b722007,0xbeb24b2221f7b270,0xb28b0e9b2ebeb9b9,0xb00eb0e5eb00e269,0xe2002876df0b0be,0x1c2886df221c8b26,0x4c4c1c8b4c1c4c4c,0x8b1c8b8b664c8b8b,0x976dffbfb1ced5df,0xdf8b1c8b668b5005,0x986df778b8b1cb86,0x2650221f7265228b,0x24b4b9b9b4b21f73,0x2b80e269b28b0e9b,0x4b2004b0e54b082b,0xb2221f8b262e20e0,0x5c76df32b3b76df2,0xcdb3c3cdb24486df,0xdfdbdb1e3cdb3c3,0x6dfdb967dfdb99c8,0x7b0e5db0e0db5a7,0x86df9dbdb955db0e,0xdb1c771edb106dfa,0xf33052240fb386df,0xb26b6b2116b6b1f9,0xe76df12b120e10e6,0x86df7b1155112121,0x5df7b211220e1215,0x6a16b12d76df2271,0xf20e1216b66b226b,0xe21e121661e1376d,0x86df286df3776df1,0x7bbb7b797cc2df2c,0x7977b2e098bbbbb,0xcdb99db000e77b1e,0xdb0e03c03c3cdb93,0x5092e09db9db955,0x7b0090db95091e,0xdf05100311e070db,0xadc2dfeb4df32d86,0x2233a3130e3b0b0b,0x7422650e20ba2233,0x4df14620046f84df,0xb61b61b41bc5f7a2,0x76144336433761b1,0x60e7262df6160e16,0x3df1eb420e474e1b,0x7441e1915df7664a,0xb25ba20e15ba77eb,0xa8221e12121185b5,0xe2a0e820e126e1,0xdf32105c76df0032,0x2e3b223bec2dffb4,0x33112203302320e3,0xab211bab1beb8892,0x22341144babab2ab,0xb0e54b0100130033,0xe2b15df4b112100e,0xcd5df3bfc2df4b0,0x9b7a7f7905466df2,0x8b9b7bb5df79b9b7,0x70e5709b29b827,0xe070e28e5df76727,0x2271e27ac8b71e20,0x96df285a3df80e27,0xb5df7bb8d7bb7229,0xbbebbb88b78bbb7c,0x5df7fd6df0e708b7,0x5770e6dfeb75879e,0x8b1e7544df8b78b5,0xb86a3df8eb0e7877,0x2e0db5df88a96dfe,0x90e1b7f7b24df192,0x12c22e14b99ab9eb,0xb91122121e191122,0xf1e91194b9d96dfe,0x5df76b6b76b70d2d,0x70276b21e6b277eb,0xe2ae5df7670070e5,0xe27227271e20e070,0x4b7a3df4b22ac7b0,0x5ba5b0e122e96df2,0x6df82e1a1a0e181e,0x1306df11a112a1d6,0x3b71d2df8a8a8a91,0xebb77fb5df7bb3b7,0x779fdb70770ebb80,0xf70e077873763007,0xe7877a356df456d,0xc0b6df8ac77406df,0xf7bb79f7bb789a8a,0x70ebb80ebb770c5d,0x7df7787a7a70ac0e,0xdf656df77e07dfa0,0x7506df0e7877a556,0x52df1b6df8f96df7,0xb6b76b780a6dfa84,0xba6b6b2771c5df76,0x777b7b70276b26,0x271e20e070e23763,0x22aa22a7b770e272,0x6df1db6df624c5df,0xb0e10af8c85df961,0x1a112a6e181e5ba5,0xdf8a8a9a8a9110b1,0x26dfd96df128c2d2,0xcaa4d2df9a998215,0x227ca2e0ca0ca0c0,0xa10f10faa2aa23ea,0x5df92ea91ea0e10e,0x9beb3d2df8c1dfd1,0xbeb5c5dfeb9b9beb,0x20b9b29b9b8b9b2e,0xeb0e5eb01c66eb,0xeb2eb1e20e0eb0e2,0x2a6dfac8b0e20b22,0x6df28a6df228a3df,0xdc0df4cdc0df229a,0xc5df3b5dfdc0df8d,0xbdc0df8bdc0df4c6,0xdf8bdc0dfdc0df8,0x8b8b1c661c8bfbdc,0xb2f5df8b1f5df0e5,0x337df0aa6df58b8,0xb1e8b254df8b558b,0xdf3a6df8bac0e8bf,0x8bba6df771e8b9a3,0x7c5df9b8b8bca6df,0xdfaf5df463de5df6,0xac763f1242652b37,0x463ee5df69c5df6b,0x242652447df346df,0xbda6dfac7fb3df12,0xf403fe5df6ac5df9,0x1242652747df466d,0xc1dfea6dfac7463f,0xf121e66df756df1e,0xdf3bf98a229a626d,0x63f9716df12e0bc5,0x5df89b9b89b8d5f8,0x9b28b9b9b824b8cc,0x58022be5df66822b,0x24b1e20e0820080e,0xbaa3df8224b222b2,0xdf2dc5df9b1e2ac8,0xb8242bf66df52e57,0xb4b8ec5df8cb3b83,0x8836632b2b2ecb8c,0x80e08800889ddb80,0xb82b2b9aa856df0b,0xb6df898ac77a80b0,0x40b0fc5df3bac2,0xc763f19240b0fb0b,0xa0d5dfa0c3ba3baa,0x3663fca2e0ca0c0c,0xdcdba055a0e0a5aa,0xea2c2c0ea9aa00aa,0xc2facc2faaca9771,0x4b5dfc2f00fc2f3c,0x33df5ec2f3c1d5df,0x344dff47dfdb35f4,0x6df0e03b6df599db,0xe01b6df796df5505,0xf56df066dfe56df0,0x1d6df9354dfcc6df,0x6df4b6df2c9433df,0xdfc96df606df2c20,0x6dfba3df4a6df116,0xacac1e9773a4df5b,0x4956df03d5df3b,0x763f19240dc466df,0x6df04d5dffc1dfac,0x3f19240dc466dfa5,0xf0b05d5dfb6fac76,0xd1df63f240fb966d,0xc566df00426d5df2,0x4e24df19816df40d,0xdf7d5df3d1dfe5f7,0x16df40dc566dfa56,0xfd6f83f7e24df198,0x3df052666df08d5d,0xebeb43f11916df53,0x9b9b2eb9d5dfeb9b,0xb0e26622b8b9b9b2,0x2ebeb2eb55eb0e2e,0xe211e15df8b113e,0xad5df16b6b16b18b,0xe10e6b26b6b12211,0x1121ce5df1057df0,0x1155112211177df2,0x211212121076df7b,0x5df7baa212121212,0x2ebaa3ba3b221102,0x23322b8b9b9b29ba,0x176df8b0ea0e2a0e,0x1aa20ea0e22b22a2,0x1411df0b001df221,0xf6d2dfa2a726df0b,0xf9751df5b5df751d,0xb56f99751df9751d,0xfd56df9156df90b0,0xb220e0b454df9956,0xe11e9aa956f11aa0,0xdf94e197e185e5b0,0x4a4dfa9a290e1706,0x7d2df892e81198aa,0x1220e183e5b0e198,0x6df90e191e191122,0xf89881198aaeb982,0x14b99ab2eb20e138,0x21121121c56df20e,0xb7e1291194beb221,0x85b83e5ba5b5ba15,0xf5e1dc6df03fe11e,0x84a4dfa9a1e1316d,0xf432df2e8125df2e,0xf9131df6b5df131d,0xf56f99131df9131d,0x6df9266df0e9533d,0x29554df9956f2276,0x19956f9a9a220e92,0xaa6ba6bc7f1e91a1,0x2332a0e6b26ba26b,0xe24400aa020e0a2,0xe27b2ea44a53df2b,0x1bd5df16b6b16b11,0x210e6b216b6b126b,0x211d77df21e131a3,0x276df7b117b7b112,0x1aa1221c1f121244,0xb1227b17b12121aa,0xa1e26b217b5df0e6,0x23e6b26b1e2a6b6b,0x1bb6df21a1a12c1f,0x2a66df7b17b7b122,0xdf7ba7b7ba9e2112,0x3eabaab0e13e2325,0x64df1a2e17c2e14b,0x3e1dc6df91074dff,0xf425df4b1eadb6df,0x1b448d2df4b10f10,0x13e412e471e1b11e,0x5df7a77a4d6df1a1,0x6df22c1f153f11b2,0xdf9b0df9d2df71fb,0xb0df2c3e9b0df8b5,0x5df5d6df2c9b0df9,0xdf22146df2d6df7e,0xdf22b66df2c2c2c6,0x2c220bda3df0bcb6,0x2b0c6df2c525df2c,0x164df2c442b0c3df,0xe16b16b2e2c3c6df,0xe1a10e6b226b6b0,0xb0ea11a2e16f5df2,0x1e1ec6df21c1f217,0x6ba26baa6ba6b1e2,0xa0e2a1e2a330e6b2,0x4e22b221ea44a0e5,0x12e471e1b11e1b44,0x77221ea3df0e13e4,0xdf14c3df117625df,0xc7719b34df7225c3,0x3df8b248f5df9b72,0xd2df7121920eebce,0x6df866df43b9af7a,0x4df19242cde3dfdb,0x6df0b2b29bf3f7f2,0xd1df41bbd2df12ac,0x4a471e1b11b1b446,0x7424149f5df7f5df,0x117a77a11e4bc1df,0x9ebebfe3df1be3df,0x9b9b5df9bc42df71,0x925f5df8b999b922,0x98b9aa291198b0e2,0xe21122bc6df92e29,0x44d1df41bcd2df90,0x4140f5df473e1b14,0xdf1442c742c20e42,0x825df7eb2d6dffa3,0x71e411eb0e12ceb1,0xbab12b2b0e1eb7eb,0xe1020e14babab0b2,0xf4b894df2b12b2b2,0xb12b1212b121925d,0x12b1d36df0b0b442,0xb1e26b2b0e104f72,0xa3e1846df20e10e6,0xc0df6b11e2c1f21a,0x6bec0df1ab5dfabe,0xc0dfec0df6bec0df,0xb2c26bec0df2b2be,0xec0df6c2ec0df9b6,0xf18c6df16b2c7b6b,0x13d6dfeb10e26e5d,0xc66df4b12c7b12c2,0xc2994df2b2beb6df,0xdf2c7b2c7b2c22c2,0x2b7b2bfb112b2a25,0xf004202c8b22c7b2,0x12df79a16df4466d,0x4df19466df004207,0x5b5ba5e1812df803,0xfe11e85b825b1e2a,0x3e2c25df2e81e20e,0x40042e0ca1b0c1ba,0xa00a410a011a3443,0xa994ea00a0e5a044,0xa5b5badd2df9c1df,0xa85e1a1a0e180e5b,0xb5ba0b885582a0b2,0xa85e1a13380e5ba5,0xa5e10b885582a0b2,0x11e55b53e5ba5b5b,0xba1e1926dfae127e,0x5035df2e50c4dfa0,0x46df52e57df0e21e,0xf2ba61df2422beb7,0x61df0b1b2b2ba61d,0x6df1e2ebfba61dfa,0x4df2b646dffb0b1e,0x5dffb1c4df12b158,0x7fb21128b2b1e213,0x1e1b1e4fb0e0b2b7,0x71b721e1b211b1e1,0x22c2c21e102fe41e,0x20e725e1235df2e7,0x2b2b83e3be3b72c7,0xa1e30b000b08db08,0xba0f4bdb4ba2b2b,0x6e6df330b4bfe6df,0x96df0b0040b09caf,0xcaf70b41f6df40bb,0x2f6df4346df00420,0x13b6b11af7b16df4,0x3e32e3b11b3b1b3b,0xe3917b12192e1211,0x42f3df10f3df1411,0x4b0b352df1f6df0b,0xd2df4b3310e34b77,0x3371e1b11e1b41be,0xe170e31343140e34,0xf0b12f3df11f3df1,0xdf2e70b362df2f6d,0xb1b3b1b0b0b3bfd2,0x30beb0b4eb40e3b0,0xb0b330e2b12b15e,0xe0bab3dffb0b0e7,0x2b2b3ba1e31e3bfb,0x30b1e3b0b3e3ba3b,0xf4bdb4ba2b2ba1e,0xabe30b4bee6df0ba,0xfdb0b2ba2ba2ba2b,0x2b10b662dffb3f6d,0x4110e3b0b1b2b2ba,0xa12b1e31310e3141,0x3b0b0b2b77a2ba2b,0x3b1b3b1b0b3b0b0b,0xb4f6df0bb96df3b,0x2b2b7e30b41f6df4,0xbfb0e0b332b12b1,0xb1662dffb0b0e70b,0xf6df0b40b0e475e1,0x5df7eb32f6df3eb5,0x11e7eb1e7443e143,0x2f6df30b42475e1b,0xb7443e1535df7eb3,0x3b1b3b1b2e3b1e7e,0x6df4e36df5f6df3b,0xb30b0e3246df42f,0x4df6f6df3a1df0e3,0xf791df332b12b1a0,0xf791df1e2df3a1d,0xfb12df0e73a1dfa,0xb2babab0b2b12afa,0x1414141e14bab1b2,0x32b30b6f6df12b22,0xb0e1635df4b2c4df,0xf4b0e0b0e12b2b12,0x1e31e42b774b2e2d,0x1e71b73e1b11b1e1,0xf2e75e1be39e41e3,0xc16df40520040e2d,0xfb2c12df7134df1,0x1b41b134dfa36df4,0x1e4146433761b1b6,0xb3f3df1611767761,0xb6ab0b0e2bab6760,0x661e1c36df2b0e14,0xa60b2b0b3f3df2b1,0x40040e0c0b1b0b1b,0x400413a311a3113,0xb93b0e0b3ea055,0x2b2b836630e00bfb,0xb1e0a67df00b08,0x1e40e050b2e00b0b,0x405e45e01e11e1b,0xdf04fe01e10e040e,0xf81df3c93c99f81,0x5c80df950e0f81df,0x92e09a03df9796df,0x1e09c96df9db0950,0xb00705a4df090e09,0x3b004e3b242424a2,0x5e0ab03df9a1e300,0xdf050e0332e0aa33,0x61b221b41bd7f775,0xe176771e41424337,0x39342370e21e0120,0xdfd96df24240db0a,0x2df0e070806df633,0x1b631df1b631df3e,0x92494dc000e631df,0xc806df010fd96df9,0xa4df2e0122b10e0d,0xe02b2b1e070dc006,0xe2df6e0dc06a4df1,0x49490e474e1b41b4,0xf191e17977113e41,0x91e70200216c3d,0x1b21b221b41b7977,0x79773e414243371b,0x200214f3df121e1,0xb1b2b2bab70e2072,0x12b4e14144babab0,0x20022b1935df4b0e,0xe1b1e44b0e0b0770,0x5e4075e01b01e11,0x73e01e10e040042e,0x1e11e1b1e401fe0,0x40e0405e4075e01b,0x401fe073e01e10e0,0x75e01b01e11e31e,0x33e01e35e01e41e3,0x6ab0b1b2b2babee0,0x1660e12b2e14144b,0x60b607702b000b2b,0x1b01e11b661b1e46,0x10e043e05e4075e0,0x63df201fe073e01e,0xa2ac53df1146f242,0x142a2b]) Qo QH QJ rfl (by decide+kernel)
def R3:=[A::E::Cd::JW,[A,E,Cd,C,F,D,AW],A::E::Bv::U::Ir,A::E::Bv::Kf,A::E::Bv::Ke,A::E::0xcccfcccccccfcccc::JW,A::E::Cs::Ip,A::E::HB::Ip,A::E::Ap::C::Nn,A::E::Ap::JW,A::E::HC::Ip,A::E::HD::Ip,A::E::Ct::JW,A::E::B4::Cu::Ir,A::E::B4::Iy,A::E::B4::Jf,A::E::EF::Ip,Jt,Mx,A::E::0xcfcfc0c0cfcfc0c0::Ip,A::E::Bi::U::Ip,A::E::Bi::JW,A::E::Bi::I3,A::E::HE::Ip,[A,E,Cu,C,F,B7,D],A::E::Cu::Kf,[A,E,Br,C,F,Ar,D],A::E::Br::JZ,A::E::U::HJ::Ir,A::E::U::FI::Ir,[A,E,U,C,Ba,F,D],[A,E,U,C,AA,F,D],[A,E,U,C,Aa,D,G],[A,E,U,C,Bn,F,D,G],[A,E,U,C,AC,F,D,G],[A,E,U,C,AK,D,G],[A,E,U,C,F,BF,D],A::E::U::Js,A::E::U::JZ,A::E::U::MB,[A,E,U,C,F,D,C1,G],[A,E,U,C,F,N,K,G],A::E::U::IJ,[A,E,U,C,S,D,Al,G],[A,E,U,C,S,D,K,G],[A,E,U,AK,D,G],A::E::U::Y::JA,[A,E,U,Y,S,D,G],[A,E,U,F,S,D,N,G],[A,E,A6,C,F,Ar,D],A::E::A6::JZ,A::E::HH::IL,A::E::EG::IY,A::E::EH::KB,A::E::Be::KN,A::E::Be::IJ,[A,E,AB,C,Aa,F,D,G],[A,E,AB,C,F,BP,D,G],[A,E,AB,C,F,D,B8,G],A::E::AB::IL,A::E::AB::ID,A::E::AB::IY,A::E::AB::JA,[A,E,AX,C,Aa,F,D,G],A::E::AX::I2,A::E::0xf0f0c000f0f0c000::I2,A::E::AG::Kt,A::E::AG::IY,A::E::C::0xf0f0f0fcf0f0f0fc::IZ,A::E::C::0xf0f0f3f0f0f0f3f0::IZ,A::E::C::0xf0f0fcf0f0f0fcf0::IZ,[A,E,C,0xf0f0ff00f0f0ff00,F,K,G],OR,[A,E,C,Cv,F,K,G],[A,E,C,Ba,F,S,D],A::Kw,[A,E,C,AA,F,S,D],A::JL,[A,E,C,HO,Aa,F,D,G],A::E::C::HP::IZ,[A,E,C,Aa,F,BP,D,G],[A,E,C,Aa,F,D,B8,G],[A,E,C,Aa,F,D,Al,G],A::E::C::Aa::L3,IV,A::E::C::FK::IZ,A::E::C::Cw::L3,A::E::C::Cw::IZ,[A,E,C,FL,F,D,Al,G],A::E::C::FL::IZ,[A,E,C,FN,AC,F,D,G],A::E::C::Ce::JA,[A,E,C,Ce,S,D,G],A::E::C::CJ::IZ,A::E::C::Cf::L3,OS,A::E::C::0xf3f0fff0f3f0fff0::IZ,A::E::C::FP::IZ,A::E::Lf,A::E::C::BN::L3,A::E::Ou,A::E::C::BE::L3,A::E::PW,[A,E,C,0xf3fff3fff0f0f0f0,F,D],[A,E,C,AE,AK,D,G],[A,E,C,AE,Y,BR,G],A::E::C::AE::JA,[A,E,C,AE,S,D,G],[A,E,C,AE,D,N,G],[A,E,C,AE,D,BR,G],[A,E,C,AE,D,K,G],Jx,PM,A::E::C::0xfc30fc30fc30fc30::IZ,A::E::C::0xfcf0cc00fcf0cc00::IZ,[A,E,C,AK,F,D,W,G],[A,E,C,AK,F,D,Al,G],A::E::C::AK::L3,A::E::Mn,[A,E,C,AK,F,W,G],A::E::C::HX::IZ,A::E::C::HY::IZ,A::E::C::0xfcfc0c0cfcfc0c0c::IZ,A::E::C::DB::IY,A::E::C::0xfcfcf0fcfcfcf0fc::IZ,A::E::Oy,A::E::C::HZ::IZ,[A,E,C,Y,F,B6,D,G],A::E::C::Y::Nn,[A,E,C,Y,F,D,AW],A::E::C::Y::LJ,A::E::PR,[A,E,C,Y,F,AI,G],[A,E,C,Y,F,BR,G],A::E::C::AQ::Nn,A::E::C::D5::LJ,[A,E,C,De,F,D,AW],[A,E,C,AH,S,D,G],[A,E,C,0xff00f0f0ff00f0f0,F,N,G],[A,E,C,0xff00fc00ff00fc00,D,G],[A,E,C,F,0xff00ff30ff00ff30,D,G],[A,E,C,F,B6,D,AW],Kz,[A,E,C,F,B6,N,G],[A,E,C,F,BF,S,D],[A,E,C,F,Cz,D,N,G],[A,E,C,F,CW,AR,D],[A,E,C,F,H5,D],A::E::OJ,[A,E,C,F,CY,D,N,G],[A,E,C,F,CY,D,G],[A,E,C,F,ER,D,Al,G],OP,[A,E,C,F,AR,AY,D],[A,E,C,F,AR,S,D],[A,E,C,F,Ar,D,Q],[A,E,C,F,B7,D,N,G],LC,[A,E,C,F,0xff30fff0ff30fff0,D,G],A::E::Ov,[A,E,C,F,BQ,D,N,G],PY,[A,E,C,F,DC,D,N,G],[A,E,C,F,DC,D,G],[A,E,C,F,DD,D,N,G],[A,E,C,F,0xffc0fff0ffc0fff0,D,G],[A,E,C,F,AY,D,AW],[A,E,C,F,AY,D,Q],[A,E,C,F,Ia,C1,G],[A,E,C,F,D7,D,G],[A,E,C,F,0xfff00f00fff00f00,D,G],[A,E,C,F,0xfff0ccc0fff0ccc0,D,G],[A,E,C,F,AZ,K,G],[A,E,C,F,0xfff0f3f0fff0f3f0,D,G],[A,E,C,F,Ib,D,Al,G],[A,E,C,F,Ib,D,G],[A,E,C,F,BH,N,G],[A,E,C,F,0xfff0ff30fff0ff30,D,G],[A,E,C,F,Ic,D,Al,G],[A,E,C,F,Ic,D,G],[A,E,C,F,S,0xfff0ffff00000000,D],[A,E,C,F,S,0xfffcccccfffccccc,D,G],[A,E,C,F,S,D,Ci,G],[A,E,C,F,S,D,BI,G],[A,E,C,F,S,D,AW],Qj,[A,E,C,F,S,D,FZ,G],[A,E,C,F,S,D,DG,G],[A,E,C,F,S,D,0xffff3330ffff3330,G],[A,E,C,F,S,D,Di,G],[A,E,C,F,S,D,W,G],[A,E,C,F,S,D,Ik,G],[A,E,C,F,S,D,AI,G],[A,E,C,F,S,W,G],[A,E,C,F,S,Al,K,G],[A,E,C,F,S,AI,G],[A,E,C,F,S,N,K,G],[A,E,C,F,ET,D,G],[A,E,C,F,0xfffcfff0fffcfff0,D,G],[A,E,C,F,D,0xffff0fffffff0000],[A,E,C,F,D,0xffff33ffffff0000],[A,E,C,F,D,0xffff3f3fffff0000],[A,E,C,F,D,F3],A::J8,[A,E,C,F,0xffff0c00ffff0c00,G],[A,E,C,F,AW,N],PA,A::Mb,[A,E,C,F,0xffff3000ffff3000,G],[A,E,C,F,0xffffc000ffffc000,G],JI,Jy,[A,E,C,F,BR,G],[A,E,C,Cz,S,D,G],[A,E,C,AT,S,D,G],[A,E,C,B7,D,K,G],[A,E,C,Af,S,D,G],[A,E,C,Af,ET,D,G],A::E::Aa::IY,A::E::PS,A::E::Bn::IY,A::E::Cf::JA,A::E::AC::IY,A::0xccccccfcccccccfc::Ip,A::Ap::C::Nn,A::Ap::JW,[A,Ap,C,F,D,AP,G],A::Ap::Iy,A::Ap::ID,Ju,A::B4::IB]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Uk:LevelN true Ql 7 R3:=levelStep_fast (nl:=1447) (nx:=QL) (decHints Qr 6545 [0x4e3b241a2b132a,0xa91e31e0aa33003b,0x53dfd53df99ad6df,0xbc3d1e030037e0ae,0x3d4b3d3d6b3d6b4b,0x4b504b4b27273d8c,0xb0b8890fbc504b05,0xb6224b0e04b2660,0x6bb1dffb64b4b60b,0x662727bb1df0b6b6,0xb60b1e60b6685050,0x1e04b224b20020b0,0x9b591df9b591df05,0xe0591df04b0b0b4b,0xb2e96df4b24b24b5,0x4b8e055e02733df0,0x42b2022e04b0b0b,0xe5b1b5b1ba5b112b,0x30b3e1a3143a3480,0x580200243a341344,0xf881a81a0e100a0e,0xb990b1b91b0b5e2d,0x9b6df1131030b304,0x2411434439110b11,0xb11000b0e50b0200,0xa93e39e3b90e0b94,0xb1e9a2b92bab6df,0xdf2b92b891e30b99,0xb30b000b098089f3,0x44112b2121a99334,0x8b9921b91b9b29b3,0x322322c54df22020,0x90e59010014004,0xb5b1b5b2190e298b,0x12210101085b5b21,0x11400436632c23e,0x98290090e580110e,0xb0a126e2df80e211,0xa6b6ba6b6ba26b22,0x77b022331e26b26b,0x322a7b3320023e30,0xf19af5df00120223,0x81e5b221e7f8234d,0x292120e1223e1211,0xb7e2df80e2119833,0xb29b9b1b9b1beb2e,0xeb0e2424eb48b9b9,0xeb312213003220b2,0x200eb0e5eb0320e0,0x1e2707dfa35df8ba,0x3c779fbbbb79f78b,0xcbbabb79fdbbb79f,0x9f879fcbbb79f8a0,0xb7bb79f79fbb79f7,0x7f77df807df7ac7d,0x7df7874b7ad54df,0xb8a5db577906df7b,0x52df0db607df8acd,0xfac07dfa8aa8db05,0xb04df8d07df87a4d,0x1df99681df3c7997,0xbb4bbb3cbbdbbb68,0x975681df00554bec,0x17df059797979700,0x59963df94b5e500,0x54bdbf07df4b51e,0xb3b1b3b23b500550,0x3000e320200e3b21,0x90e590300312b2b1,0x3dfeb261e291e300,0x529b63df13eb2345,0x29b12b0162c35df9,0xe54df0e25999b29b,0x120029553df0b0e2,0xb9b29b2295002912,0xe2020908b9921b91,0x3223300322f54df0,0xe2998b905503003,0xb2a6b6ba6ba6b6b9,0x322a070a7b333e26,0xba66a3b62000e25e,0x7df60703327273b3,0xc2002336361e36c6,0x3c3cdb0e3cdb0e3,0x7833df1a6dfdbdb0,0xdb8db8dbdb8db7db,0x7dbdb0087907dfdb,0x8b3c993c93c1e07b,0xb0e0790db90e03c0,0x9d63df9407df955d,0x7b08b2e05093e09,0xecb8cb9b800714df,0x804b824b280ecb81,0xe082660b80080e5,0xe868861e81c1c228,0x80ecb81ecb8cbcb0,0x8fb80bc84b884b4b,0x1c5588d17dfbc858,0x4c9b1c2e81c1e81c,0xdf2eb2eb4e4c1c9b,0x51c00b0b933df2a6,0x1c0e01c266001c0e,0x8c60b0b6bc0e1c22,0xc4c1c8c317df881c,0x4df8b1c4e4c1c1c4,0xfba33df3a6df8b86,0x1c5667b3dfbc1cfb,0x6bc1c551c0437df0,0x417df881cbc6fbfb,0x14b6abab6ab6abbc,0xf1e67c63e126162e,0x2c37df02b64bf35d,0xb0bcb6df90f83665,0xa90f816652547df0,0x164e1865b5b6aa66,0x81e6a6a3e1b64df6,0x8cbcb8cb9b8682e6,0x2b2b4b824b282ecb,0x80e0820080e58066,0x18890fbc62b2b622,0xdf52f57df06ff5df,0xc3cdb045df32b595,0xdf9dbdb3e3cdbdb3,0x4a6dfdb717df9964,0xba06df517dfb33df,0xe5db0e0db517f0ed,0x17dfdb55db0e0db0,0x88db8a4dfbc2edb8,0x5df20db1cdbdb8db,0x36df1534df107bd8,0xdf0b0fb495df0b0b,0xb1ab6b115f305f85,0x2b1b26df4e14b4ea,0x12211277df9119c1,0xb4b66695df911551,0x85df8c4b4be35df4,0xb785dfc26df16a6,0xa5e18e2df36411df,0xe85b63e5ba5b665b,0xa9e1c64df00fe160,0x4dfdb6df6883e6a6,0x3b3af18c5f3df217,0xe33b63b3b63b63b1,0x62e11e3636360e11,0x12bc04df0ba85df6,0xbcbcb8cbacb814f8,0x2e08a4b884bcbcbd,0x3e00e8a80067df08,0xc01e3cdbdb3c3cdb,0x5a6df9664df9db03,0xb55dbb06df0c33df,0xb50db1e050db4e0d,0x814df1e080db0dbd,0x2baeb305100311e0,0x2b313220e3b0b2ba,0x5b6a0b0b2ba223e3,0x2661e1613311865b,0x1d26dfeb6df68552,0xe2be75df5216122,0xdf6b8d0df745df3,0xdf8c1e8d0df6b8d,0xdfa2121bc8d0df8d,0xdf2b2be26df7ceb6,0x77df9e17df29ca94,0x75df0e5bc9228c12,0x2b2bf17dff75df9d,0x5dfbcbc8c8ca94df,0x1448c8c845dfbc64,0x7df37ca45df7c467,0xc75df52367df2056,0x127dfb45df3427df,0xb307200320763df7,0x305eb00320c45df0,0x202f26df4d45dfeb,0x2b627df2b059c003,0xba2b19e2dfe45df3,0x310e344110e3b0b2,0xb0b2baa2b12b1e31,0x3300b323445e3b0,0x332b2bd04df627df,0xfae2df651df651df,0xf24f651dfe1f651d,0xf67003df01f4afe1,0xb00eb29b1b22f45d,0x200212a11e024248,0xb0c1ba0e0a62e070,0xe024240c00eb0ca1,0xaa4e070a00a12a11,0x2ba7c997113230e0,0xba3e32b3130e3b0b,0xb661b61b0b0b1e02,0x11003430e47001b1,0x6a9e031130e070e0,0x13131180021b66a,0xe013310080600110,0x47001b1b661b0016,0xe070e011003430e,0xba3e05072e01331,0x5a2e00ba225000c,0x5b1b66a020e0211,0x3106001100141480,0x8005b5ba0016e013,0xe0110800111e01e1,0xb9b66ea1dffb6011,0xb0e6262ebea1df0,0xb0b60b6850501e6,0xbb61df9b229b2002,0x1df051e09bb61df9,0xe0b61df09b0b0bb6,0x1e02654df2886df1,0x3df0b29a6df8a6df,0xb317df0e055e0204,0x1df02ae0684df0b0,0xdffb4c66981df698,0x669f6df6b86df981,0x50e6fb2e6fb0e68b,0x5005fbfb6fbfb650,0x3d0df8d8b8b3d0df,0x53d0df58d3d0df8d,0xdf8dfbfb3d0df1e,0x8d3d0df003d0df3d,0xe58b754df8b986df,0xffb8bca6dfba6df1,0x7dfdf6df8b143d,0x17df0e0236df8b00,0xc27df784dffbfb4,0xf41e5002e53c4df0,0xb6262670d65df601,0x348b9b9b21b9b1b0,0x8b220b7c40402a34,0x55020023223155df,0x32f65df903df6220,0x67737dffcf2246f0,0x42002022175df60b,0xeb022375df6eb4,0x77df336df4fb6df6,0x8c202475df2b2b7,0x1b661b61bbe2df60,0x1144143430e4760e,0x1075df767701f616,0x6705502002321613,0xabeb1bab1bebabab,0xdf12b06014144bab,0x13003355df4b0b3,0x436df1eb4b055010,0xe5bde2df1053100,0xe141480e5b1b5b1b,0x888c937df1120202,0x10e01130038455df,0xe100094df0e5801,0x6eb24ce2df88c0e8,0x1df6f51df1001010,0xf51dff51df1b66f5,0x62b62b2b242450f6,0x10013006032e62b,0x60b20c6df650f055,0x4df816652547df2b,0xb0012062e16df426,0x1865b5b6a6af7f70,0x611e6a60e1313441,0xbab1b0eab68b64df,0xdf1103034b1eab11,0x1f37df23231e11c6,0x8c14b655df4b4b0e,0x54b0410e0140e121,0x18c4b1100a64df0e,0x6aee2df600a026a2,0x131311865b21b66a,0x200243341e6222e,0x865b5b1b66a22055,0x2433466a62e1414,0xb1b23e1b68055020,0x2020441403034471,0x57040041e1855df7,0xe7f0df221100eb0e,0x3c6dfda6df002254,0x6df107dfcf5df7bf,0x554c4dfd27df2263,0x364df501e15955df,0x736df14c6df02200,0xb0eab1ab0f2df401,0xd5df14b0eab1bab1,0xdf110736df03013d,0xdf647df2020115c6,0x44114a55df4b9a4,0xdf0fe2df4b055040,0x16e27df2207df7c6,0x66b6b21f2df40010,0xe266b66b21b666b,0x60e26c6df0203063,0x20550400442b2b46,0x7bb7abb66bba1e72,0x7bbbb00bbbb1e83e,0x600a68680e0700ae,0xba66a800871e02e7,0x11e60e166e1865b5,0xf0e680e62a621e16,0xab5b22ab1268044d,0x1ec6df1120e14b99,0xdf21994b9112120e,0x9282929291121ef3,0x6129050b00120219,0x5ba66a08f8334df1,0x611e611331e1865b,0x9b92681e62a621e1,0x62e2121618b65b66,0x244df161291e60e2,0xf0e681e60e26268b,0x9e182e5b25b5b218,0xe189886a6a2a90e2,0xf82288221e121221,0x5b2c9f691e862f2d,0x886a6a29227e183e,0x80e21e121220e189,0xa66a1e168863f2df,0x60e85b625b1e21e1,0xdf6686861e202fe1,0x5ba1e13e29e18d55,0x1e85b83e5b1e1a5b,0xdfa9a5e1416dfce1,0x12118e55df3e8da4,0x21b11e1bd9f2e83e,0x343443430e471b1b,0x213230e17a77a14,0xba221200a0e57020,0x34348b9b9b21b9b1,0x1331aa20ea404022,0x200a0e5a0220e0a2,0x200216a14016df42,0xa1674f2df7072002,0xa1836df405600a16,0xb5f2df0520022016,0x43430e4760e1b661,0x3630e17677160e14,0xb670060e57020021,0x1144016df4e474e1,0xa11a1e17a77eba1a,0x6aaaf700a1e70200,0x62e1414865b5b1b6,0x50200213630e1661,0x9921b91b0b681105,0x119c6df1130304b,0x212120e194b404,0xb1b3b3b1e2105502,0x2a3030330e3b21b3,0x200212b2b12e3030,0x661b241a2a220550,0x4414303044760e1b,0x200212160e17677,0x21b91b9b9b267055,0x3030902c86df8b99,0x1e2bc6dfac6df22,0xe2112998b929404,0x90e590220e0921,0x661b41b6f2df92e2,0x30304060e4760e1b,0x161e176771144146,0x6770060e57020021,0xe3b12b1a2ba33247,0xe36330e3b63b660,0x47df8660e36363aa,0x66069f3df2b62ba,0x63b363b3b696000b,0xaa0e36333b60e3b6,0xa660e360e3636366,0xf3df6f3df66c47df,0xd3c969055050056a,0xe9db99dd98b3c99d,0xf9c80df0e9cc6df1,0x6799669b84df717d,0x99d47df947df97b9,0xe0659bf3df7f3df,0xb221b42669009556,0x4224142420e471e1,0xcf3df121e179770e,0x3b13b97072020091,0xe31331e3b5b3b5b,0xe31390e1dc6df11,0x90091df3df191e19,0xab5b22ab12990880,0xc6df112120e14b99,0x21e1994b91120e1e,0x1082020091ef3df1,0xbcb00b88cb3b8992,0x81e05636384b9800,0xf002b1e02b1e09d0,0x1df3ce01df3ce01d,0x796df0e01df00ee0,0xdf5c06df09363df9,0xa4df0dbdb17f58a0,0xdf3e0914df3e080a,0x3b3baa3b3ba00914,0x3e3a163df9a3b00,0x5b5b6a00fe030030,0x1e1611e611331186,0x5000c0ca0ca681e0,0xe050021e05020233,0x201e1a66a1e100a1,0xe01e15e05e1085e0,0xa2ba6e010016e084,0x424226b0021b2b2b,0xa3b3ba3bace04e32,0xe3ab03df9a3b003b,0xb2b2ba2baee03303,0x303e324243b000b1,0x3b003b3ba3bace03,0xb1dffb69e03002e3,0x4b0b1df0b9b2b2b0,0xe2b0e60e2b622b2,0x12032002685050,0x3b3b0b0b3b5af72b,0xb4b90b3b0b3b3b0b,0xb02b01e303030b30,0x3000b89ddb0b00e2,0x4b0b0b657df0bdb3,0x1df8a0ccba4b8b8b,0xdf3c8e31dfcbcbe3,0x55cbe31dfdbdbe31,0xb8a4b8ba5e31df00,0x50058b4b8b4b84b4,0x500db85004e58aa8,0x1beb4d4d51e05500,0x323eb30e4deb1b4d,0xdf1a1df03030e0b2,0xeb857df2b02b0f55,0x3300ebeb05503003,0x1b0e3b822dfbc305,0x3df7b6df1e3b1b3b,0xc2e30300e32424c4,0xe0338ca57df2020b,0x6b3df0e5bc0330,0xeb2beb2468c8c6,0xb2bd51df2bd51df3,0xbd51dfd51df0b1b2,0xb22b23232b32bebf,0xb2b165dffb030362,0xfb90b0b055030032,0xe2b990b3b2b2b4b,0x2b2b632b37b72b8,0xa3b62b000e0b902b,0x3a2b2ba3b0ba2b2b,0xb03362b2b0e32b0e,0xb0e3c2b00a60b602,0x8b6df03c03c3cdbd,0xf09db92e6dfd43df,0xb50edb216df0d06d,0xdb0e0800db0db05d,0x12b1933e050db3e0,0xba2b1922df7b2b00,0x1414110e6b21b2b2,0x12205502002127e3,0x40e3b0b1b2b2ba2b,0x2b1e313e310e3141,0x1420b0b055020021,0x10e42471b1b22e1b,0x3df14221e4204044,0x2210365df763633b,0xe04411f67df20e10,0x232200eb0e570440,0xdfa22dfb21df0549,0xdf1b3f0df1b0e3f0,0x4df5dffc6df1e3f0,0x5dfb21df92323040,0xdf99667df2020946,0xe5b21df04004e04,0xf2dfb21df00063df,0x67df2b257df96307,0xb2b6bb22df7b4005,0xe22b0e6b21b2b2b6,0x2b617df020402b40,0x41e2665df7b632b3,0x20012b1220550400,0xb0b1b2b2bac22df7,0x5010017e324240e3,0x98b3b93b2d0b0b05,0x8b963630ea9a92d9,0x99099050059fc7b7,0x6df99dd98b3c99dd,0xb9b94df99db3e91d,0x90095005935f7b78,0x2b2b0c62b0c0ca0e,0x3df2ba2b2b662b6,0xe5b1b5b1ba06a05,0xa810100e1414118,0xe580200280e1303,0xe3b1b3b1ba0b800a,0x7d3e30303324241,0xa9c9c05502002303,0x24240e0ceb1b0c1b,0x3030aa1010aa0b0b,0xeb00a0e5a02002aa,0x936df0e151e5baeb,0x1005a555c4dfa1e1,0x6a00a50403dfa512,0x662e1414865b21b6,0x6a22055020023030,0xb5b1b66a052b00a0,0x60e160e141411865,0x20021163030101e,0xe3baa3b680060e56,0xe3230033f43dfa51,0x3dfa55434dfa3350,0xb2b2bad22df50020,0x30303314140e3b21,0xa2ba22055020022e,0xe3b0b1b2b2ba2b00,0x2e30303324242ba0,0xf0b0b055020022ba,0xf0bfb69b2b2b1b1d,0x60e2b622b2eb1b1d,0x200205502b2b662b,0xb2b00a20401a2a68,0x3ba66a620030a2b4,0x36360e3a66a3b63b,0x68a0df055050053e,0xdf3c601df3c601df,0xf9b8f9af6df1e601,0x817dfdbe06dfd67d,0x6c84df17fc84dfdb,0xb67df5005dbdb1e,0x68200102668a0df0,0x22b8f2df2002022b,0x9f2df20020220010,0xf82002200210b168,0x2df200a0a168af2d,0xa1f04df30b68bf,0xba68cf2df8200a8c,0xb1141480e5b1b5b1,0x200aa1a80e1a110,0x15b10a1f42df8077,0xe33e180e5ba5b5ba,0xdf13380e30b31310,0xf808808c00a81f04,0xe22df3030113632d,0x1df0b1b2b2b491df,0xb0402b42b2bfb649,0x42b2b662b62b602,0xb2b2bab60b055040,0xb101010114b690b1,0x55020022b1661e12,0xcbdb4b994b660b60,0xcb2e0cb01e8dbcb,0xe85e01e894b94b1e,0x81ebb1e78e056e01,0x5e73e0bb2e0bb01e,0xe0ca4df6e01e89e0,0xbb01e4b1ebb1e78,0xe072e05e73e0bb2e,0xb1e28e056e01e4b3,0x5e21e09b2e0205e9,0x84dfdbc67dfdb7e0,0xc99161df8e056e08,0xb161dfdb3c3cdb3,0x1df2e0161df03c0b,0xdf9954df9db3e016,0xf06df2e090b0b2b6,0xe0984df0b0bdb3e0,0x1e48e052e0ba4df2,0x75e01b01e11b661b,0xe073e01e15e05e40,0xe0a3b3ba1e31e3be,0xf9a1e31e03b003b1,0x32e01e35e0a943d,0xf2d801df2d992dae,0x1df2d801df2d801d,0x1df2e0801df02d80,0xb54df9a86df1e080,0x4e09a43df94b6df9,0xb3dfd67df517df05,0xe0fa4df6e0a84df1,0xdb66db3c99031dfb,0xf03c031df3c031df,0xb1e0031df2e0031d,0x9b43df95b6df966d,0xe06db6dbd16df6e0,0x201e11e31e1ce054,0xe35e03e11e3085e0,0x1e31e400fe034e01,0xe41e3075e01b01e1,0xe4ee033e01e35e01,0x75e01b01e11e1b1,0xee073e01e17e05e4,0x85e05b01e11e31e1,0x4e01e35e03e11e30,0x1a5b5ba1e100fe03,0x7e07e1085e05b01e,0x2bab02fe084e01e1,0x132b414114b6ab0b,0xdf60b34034660e13,0xbfb6da1df0b2bda1,0x2b62b32b32beb2b2,0x65522b22b3203266,0x2118b92b9b92660b,0xb2298b33290e22b2,0xa8f90e2112332322,0x1df0b6b2b2b391df,0x2b12b2bfb391df39,0xb32b322b212bf6df,0x22b332a65dffb112,0xb2b55920b2b232b,0xf0b6b2b2b491df0b,0x12b2bfb491df491d,0x7df22b212bf6df2b,0x65dffb2b9c0e2bf1,0x2b55910b2b22b2bb,0x14b6ab0b2bab0b0b,0x1403412b312b4141,0x1df60b2b60b2b2b1,0xdf4d6df50f660ee8,0x244242620e644ef5,0xb2b6014df777df00,0x2df3e650f6601f62,0xfa1df0b2bfa1dff2,0x61203212b3622fb6,0x60b62b622b20e2b6,0x1262e268b669b926,0xdf0e626211002112,0xbfb6ab1df0b6ab1,0xb12112161662260b,0xb2ba1e31e2662260,0x3e21e306b5e020a2,0xe3bee033e01e35e0,0xb3e3ba2b2ba1e31,0xbab6dfa1e30b1e3b,0x990b1e9a004df2b2,0x2ba7e3d84df2e30b,0x77df90b2ba2ba2ba,0xb0ba2b2ba0b68f9c,0x1311e3112a2ba0e3,0xba2ba2a2b22ba1e3,0xb6b3b6b0b3b0e0b2,0xb32120b90b0b93b3,0x332b12b12b2b5e30,0x90b0e7b0b0b90e0b,0xb3b6b3b3b233b68f,0x84df3214e233b3b6,0x2b12990e32320e3e,0x90e7b0e90e2332b1,0x6b2b2b9b92032df9,0x3292e22c2b2e28b9,0xe212198b6c4df32b,0xb2b9ef2df90e2110,0x212b2b11e31e22b7,0x1e211e33e6b26b1e,0xb12b12121be35e21,0x6b26b126b11b3e22,0x17b2e310e324330e,0x22122]) Qo QH QJ rfl (by decide+kernel)
def RE:L LN:=((RY++(RZ++R0))++(R1++(R2++R3)))
theorem To:LevelN true Ql 7 RE:=(LevelN_append (LevelN_append Uf (LevelN_append Ug Uh)) (LevelN_append Ui (LevelN_append Uj Uk)))
def Tr:=toC16 RE
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Tq:1511=RE.length:=by decide+kernel
def R4:=[0xcc000000cc::Iq,EW::Iq,EX::Iq,0xf0000000f00::Iq,Z::Io,Z::Kh,0x303000003030::Iq,0x330000003300::Iq,0xc0c00000c0c0::Iq,F7::Iq,By::M::Io,By::Ob,By::IK,By::Ac::IF,By::IA,By::A::Mp,0xf0000000f000::Iq,Am::M::Io,Am::P1,Am::Oc,Am::MC,Am::Ak::IF,Am::IK,Am::NL,Am::JB,Am::A::Cr::IC,Am::Qi,Am::JV,[Am,A,E,C,De,F,D,G],Am::Kz,Am::Na,Am::IA,Am::IU,Am::K1,B9::Iq,AD::M::Io,AD::P::IN,AD::Ob,AD::Ag::IF,AD::IK,AD::LZ,AD::Ji,AD::A::E::Dx::Ip,[AD,A,E,C,Cv,F,D,G],AD::JV,AD::IA,AD::Jz,0xffcc0000ffcc::Iq,Ck::IA,Ck::Iq,M::P::Io,M::MO,M::Ms,M::R::Io,M::Nt,M::NJ,M::PZ,M::Lr,M::Jp,M::Kj,M::JU,M::M5,M::Iz,M::A::Jv,M::Kh,M::Lw,M::IH,Cl::IA,Cl::Iq,F9::IA,0x30003000300030::Iq,Gf::Iq,P::Ob,P::O::IN,P::Ag::Iq,P::NM,P::IK,P::LZ,P::Ax::IN,P::PJ,P::ME,P::JT,P::N5,P::Li,P::A::KP,P::IV,P::JV,[P,A,E,C,F,BP,D,G],P::IA,P::OT,P::Kd,P::Jc,P::JC,[P,A,E,C,AY,D,G],P::PP,Cm::Iq,O::Ag::Iq,O::Oc,O::MC,O::NH,O::Ab::Kp,O::NM,O::IK,O::NL,O::ME,O::JB,O::Ji,O::A::Ah::IC,O::Jq,O::A::Bh::IC,O::A::E::MA,O::A::E::U::IZ,O::JV,[O,A,E,C,AQ,F,D,G],[O,A,E,C,F,CW,D,G],O::Ld,O::Na,O::IA,O::A::JH,O::Kd,O::Jc,O::JC,O::LX,O::Ju,E5::Iq,Ad::JV,Ad::A::PC,Ad::Iq,Lq,Ag::Oc,Ag::MC,Ag::IK,Ag::Ks,Ag::JB,Ag::Jk,Ag::IA,Ag::A::Mp,Ag::K1,BB::Kd,BB::Iq,Ai::Jc,Ai::Iq,Ej::Io,Gv::Iq,Dq::Iq,R::NM,R::IK,R::LZ,R::AN::Kp,R::AN::IW,R::PJ,R::ME,R::A::At::Ip,R::JT,R::A::KP,[R,A,E,C,FO,F,D,G],R::JV,R::IA,R::Qd,R::Kd,R::Jc,R::JC,R::A::E::Y::IZ,Cn::Iq,CD::Iq,Ab::NM,Ab::IK,Ab::LZ,Ab::ME,Ab::N5,Ab::A::KP,[Ab,A,E,C,D4,F,D,G],Ab::JV,Ab::IA,Ab::LG,Ab::Kd,Ab::Jc,Ab::JC,Ab::M6,DO::Iq,Dr::Iq,Ak::IK,Ak::Ks,Ak::JB,Ak::Jk,Ak::IA,Ak::Jz,Bk::Kd,Bk::Iq,Ay::JC,P4,H::NJ,H::PZ,Ls,H::Lr,H::A::CT::It,H::Jp,H::A::Bh::It,H::A::Mk,H::Kj,H::A::E::A6::Ir,H::J1,H::A::E::CU::Ir,H::JU,H::A::E::Ly,Lg,H::M5,H::Iz,H::Jw,LY,H::Kh,P5,P6,B2::Jk,B2::A::E::U::Ok,B2::IF,BT::Kj,Qg,J::I::IC,KH,0x3000300030003000::Iq,AN::A::At::E::IZ,AN::JB,AN::A::E::B4::Ip,AN::P8,AN::LC,AN::IA,AN::Jc,AN::JC,AN::M3,GS::Iq,AF::JB,AF::Iq,Ax::Ac::IW,Ax::A::CI::IC,Ax::Ji,Ax::A::Bh::Ip,[Ax,A,E,C,Cf,F,D,G],Ax::IA,Ax::Jc,Ax::JC,Ax::M3,Ax::A::Kt,Fn::Iq,CP::IA,CP::Iq,Ac::Ks,Ac::JB,Ac::JT,Ac::Jk,Ac::IA,Ac::Jz,AL::Jc,Qb,Ae::JC,Ae::Iq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Ul:LevelN true Ql 8 R4:=levelStep_fast (nl:=1511) (nx:=Tr) (decHints Qr 19261 [0x6df4001b0e01b0e0,0x30e0d17df0e02d,0xb01e11e1b1e48e01,0x1e042e05e4075e01,0x1d1b05fe073e01e1,0xdf21e0d46df3b1e0,0x3004d6df41e08b7,0xb5c2e055e0767df0,0x3b0a2b2ba1e31e3,0x2b2bbcfa1e303b5e,0x32e01e35e0a11f,0x4001b0e01b02fe03,0xe48e010e010e0200,0x5e01b01e11b661b1,0x73e01e15e05e407,0x10e05b0e01b04fe,0x8e0100127df0040e,0x5e05b01e1a66a1e1,0x84e01e15e05e108,0x20f5c05c5c8e016e,0x5c05c00e55c05c0,0x20f59e20f00f5c,0x61fb0f91f80f520f,0x500552f83f62fe2f,0x5005e0fd9fb3f81f,0x20f2e0d2f5072f05,0xe08a7df4e0553e0,0xf6620f20f9920f5,0x2e020f2e020f02e2,0xc9f9c4f96671f20f,0xd4fa3f2e0f2f2e09,0x3e053e003f0693f6,0x3e0ccf2e013f042f,0xe03002006b0e01b,0x2e055e010e0567df,0x20a6b6ba1e31e25c,0x35e01e21e306b5e0,0xe01b03fe034e01e,0xe0e17df0e01005b,0xa5b5ba1e18e01003,0x7e07e1085e0201e1,0x1bbe015e083e01e1,0x400c46df1b1e01d,0xe055e010e010e030,0x1b01e11e31e45c2,0x1e35e01e41e3075e,0x1e01d1b03fe033e0,0x7df0e0400b46df1b,0xa7df0e010030e0f1,0xe1b1e45c2e052e0b,0x5e4075e01b01e11,0x20afe073e01e17e,0xe020e020e020020e,0xe055e055e020e020,0x4b9b9b4b1e9b1e27,0xf4b022e05e21e020,0x3026e0204ba1f77,0x5b13310102253df1,0x2e131f93df311ab1,0x1b1bab4b1817a0df,0x3f11441121b5f4ab,0x87f0e54b0200212,0x3f10b2e14b1eab10,0xba1f4b4ba5f4b112,0xbe0df0e03b8e04,0xe0585df255df1e05,0xa65df0e0055df31,0xbe0df5e0765df0e,0xfbe0df79977e053e,0xbe0dfbe0dfbbbe0d,0xbe0df04becbb4bbb,0x5f2e0979797971e0,0x45e04ba5f33f4b00,0xe4240440916df24,0x2e21e04401404040,0xe12111e20e01b,0x1e11e1b1e40200e2,0xe104405e400e51b0,0x5b1011005f00e501,0x10101e1316311ab1,0x14e0df12a101022b,0xb0eab1bab1bab618,0xe123f110b1e14144,0x50200223f133f4b0,0x22e04b77f4b4b05,0x1e41e053e013e040,0x4075e01b01e11e1b,0xe073e01e12e0405e,0xe010e05b0e01b02f,0xca7df0e010030040,0x11e31e15c2e052e0,0x3e11e3085e05b01e,0x505fe034e01e35e0,0x1df0e09b0e05c2e0,0x5a2df0e020e028,0xc2df0e07c2df0e02,0x29b8e0554e055e04,0x281df9b4c9b1c9b2,0x1c1e0509b281df9b,0x2a02df2c5f2e9f2,0xe0f9f1ca7f1c1e05,0xe2df2af04053e052,0x440af0e3f0e43df0,0x243b0df1b1b3b0df,0x111f2b92b1192242,0xe735ffcb80dff3f,0xb3b0df733dffcc7f,0x7f04f3aa3b0df3b3,0xe23343fb7f5aff,0x35f2e3b0df055020,0x2d5ff3f27c7ca22a,0x2df35f0e9e5f35f9,0x343233b31b3223a0,0x377336313064df0e,0xa32331e3b664df63,0xb05502002ab7f18f,0x7faa33232e3b33b3,0x9fc80df90e321e3d,0xf33b35b32a4dfa3e,0x336313a0e313e84d,0x3ba3ba994df63388,0x5020020e3a4af22a,0x2e3a3315f2e3b305,0x9f17f17f0e3e7f9c,0x3b30330a85df533f,0x330fb4df301e3030,0x5523c4df53003030,0x5052520e01e23b52,0x3ba1e33b223b5025,0xf2a1e300e53b0a3b,0xe30e7f2e305202d5,0x3b0e051e0550300,0xf0e0935df0e03b0e,0xb65df0e0300535d,0x33e03b5e0665df0e,0x3ba33b1e31e3b7e0,0x5f9a1e31e03b0a3b,0x13e032e01e31e0ae,0xba112020ad5df2a0,0xa12214a1e249b1b1,0x4d5df9a787aa2a1a,0x822dfa23229b23b2,0x9b02502002a23322,0xa0e2a0e2a28b9922,0xc1b1ba2290ea22,0xe4a0a0ca6dfaa04,0x11a2244a2696df2a,0xe7aa41fa1bcf0ea,0xc3ba3ba486dfaca,0xfa2e0ca0c0ca14fa,0x52a0e0a0e23aa335,0x2c2aa2aa00a0e5a0,0xdfa990ea2aa2aa2c,0x2203b01b0c5fbf0,0x109c6df031e020e,0x4e3bac6df0e072e,0xe0a0af9a1e3003b0,0xb2e030033e0aa335,0xdf03042023e03b06,0xe07b2e07d6df08d6,0x23b223b3b2ad6df0,0x1e31e02a33003b00,0x12df712df2224fa2,0x31b31e030037e028,0x3357df20e343233b,0x337b7332313857df,0x223b33b3b2a57df6,0x32a0e32330e3b23b,0xfa290e320e315f32,0x22c12dfb12df2208,0x3b05b0220520200,0x767dfa030107d6df,0x167df0e085e0a0e0,0xa3b003b3baa3b3ba,0xe03003003e321af2,0x6df08d6df03b03be,0x7df001a0a3e0309c,0x7df0e0241df0e086,0xb003ba3b3ba3ba66,0x3003003e320af2a3,0x2242249b1b1b9de0,0x90200e201012b2b1,0x77df9977b7992911,0xe2a28b9923b229bf,0x998b922923af3231,0xb32205202002235f,0xb0e3139d6df33b35,0xd83363387dfa3132,0xb3ba33b197df6330,0x2b7f2ad7f31e3ba3,0xdf0e30b0e3a3a0e3,0xdf05502002338a0,0x3b0e03b0e0a7f8a,0xac6df0e0ad6df0e,0x7df0e0667df0e030,0x3b50e06a7df0e016,0xe03b0a3b3ba1e31e,0x5e0ac7f9a1e303b5,0x5fe031e032e01e3,0x3e0867df0033e03b,0x1e31e3b6a7df5e05,0x303b5e03b0a3b3ba,0x301e35e0af3f9a1e,0xe020e0203fe031e0,0xe030e020e040e020,0x6b9b1e28e010e020,0xe0206b9b6b9b6b9b,0xdf1e022e05e208b5,0x2dfc22dff22dfe22,0x2fe08b0e022e0d2,0x1df0e09b8e0b22df,0xe04a2df0e020e038,0x2008b2df0e098f0,0x9e053e052e070f0e,0x1df9b381df4b224b,0xb1e05080b0b89b38,0xdf0b2132df824b24,0x6e080b0b81e02032,0x1923df8e1ab5e105,0xbab5e1202fe1a6f1,0xb92ab95bab25bab5,0x8929929e15b4b88a,0x2df924b826af984b,0x15b15b15c3dfa103,0xa81812b0e131a31e,0x3e1832df1a15ba5b,0xb100a0e58020021a,0xb0e1a811a0e181e5,0x10334df5110b8180,0x4df101101105b101,0x255250e0102e1030,0x2551e052521e15b5,0x5b1e1a5b5ba1e150,0x101105e100e55b01,0x110432df00e501e,0xf0e0621df0e03b9e,0xf0e0335df0e0a35d,0xdf5e050030e0355d,0x4b994b9e053e0621,0xa621df0ccb621dfa,0xa1e0621df08cbcb8,0x6af4b9532df8a4b9,0x432df6e08aa81e08,0x310101c5df210300,0x131a34114ab11b13,0xe12ab25b2917120e,0x20021e1732df121,0x214b992210022552,0x2e10e20e190ea1e1,0x11676dfee151e15b,0x2a5b5ba15bbe1c0f,0x12be11e85b821e5b,0x21e12c5e1632df5e,0x82882532df2e82a9,0x10105b05b0132df,0xe011e0a0e0127dfa,0x3e18005ba5b5ba3,0x111e05082e01e10,0x105b05b1e010e080,0x7df00103a0a3e010,0x8005ba5b5ba1e022,0xe01e1080011003e1,0x34114ab11b10e017,0xdf21010221010316,0x2ab12617120e1257,0x112120e14b9925b2,0x1e1994b91e1632df,0x52020021332df12,0x31e15b15b10e20e1,0x12b1287dfa0e1316,0xe5ba5b5ba15b618,0xb0e1a1a80e1a5e18,0xe00b805502002810,0xe0227df2e01005b2,0xb5ba1e13e050e012,0x7e1085e05b01e1a5,0xe011e083e01e17e0,0xe040e010e020e029,0xe010e010e030e020,0x1e16bab6bab1e18,0xe012e07e104b5e02,0x9e015e04b3e01e11,0x131631a0b10ba5ba,0xa68862b2b2aa132b,0xb0ba0e0c0ba0b0b,0x2ba2b2b1ea664ea,0xb0a0b0a32df0b2b0,0xf71df0e01b0e00b0,0x127df0e040e020e0,0x10e0767df0e030e0,0xc0ca0c99f71df8e0,0xe0f71df0a0b0baa0,0xb0baac32df9a0dc5,0xd32df2e01ea5e0a0,0x77e0b32df5e0dc00,0x290dffc570fb58b0,0xc7227290df8b9b8b,0xb8b83ffce23df8bf,0xb290df1e74b0b0b4,0x8f7290dfbb9b79b9,0x2df8aff32df709f2,0x6b2df542dff5f7db,0xdf7227220700b2e2,0xdf4b9b290df9b290,0xf24b290df0b0b290,0x272290df9b9b290d,0xe2242df1e228f727,0xb042df0b0b7af4b1,0xb22a02df742df24,0x2df0ba42df38f82f,0xdf5fb00b142df203,0xb5c932df0fb5453,0xd39ffb4cfb39fed5,0x1a3dffb1cfbedfbe,0xbfb0b0bfbfbd9fed,0xb9b4c39f0b9d9df,0xdff32df0b39f4c9b,0xf20b3d2df201f552,0xdf0a2df452df352d,0x48f0b64fbaf1c1a2,0x9f20b00b00b20b0d,0x1c4c4c1c4c39f4c3,0xb4c39f0b0b39f39f,0x1c0b39f39f4c39f0,0xf152df1cc42dfdcf,0x2df042df0b0b252d,0x1c0ba1f852df0b05,0xaafd42df48f0bbaf,0xb1c952df0bf42df,0xf1e59af0b0becf0e,0x5d2f2e5222e59c0d,0x52e29c0df525522e,0xdf9b229b70f0e52,0x9c0df9b9c0df9b9c,0xc0df9c0df9b9c0df,0x2df2fcf2162df9b9,0x8f362df2142df226,0x7065607062df9af5,0x227b9f8b68bb9f65,0x8b66b0f6f54df667,0x9b79b9bb9f1e74b6,0x70e266f34f7b9fbb,0x4bf5f78c2df4b68f,0x2722070eb22eb2df,0xbb9f660eb9f72b9f,0xb9bb9f24b3d9b4b9,0x7daf1e234f72b9f9,0x4b1e2eaf272b62df,0xdf22e9f626c42df6,0x6fcf24bd62dfc62,0xd6cb390df6560656,0xdf664b67d6390df7,0x61e867d66e0f6394,0xdfcb9b69bcb390df,0xdf4b2624b68f6390,0xf072df80d78f6392,0xf0572df272df2664,0xb52172df9c06ec2d,0x90df390df4b3dcb4,0x8cbcb8cb390df663,0xdf390dfcb390df9c,0xb8f62df664bcb390,0x89c4b372df4b84b4,0xafd42df78f6072df,0xdf86f9f69cf42dfa,0x62df9c8672df472,0x9b9225c202525202,0x98b8b91e28b8b98b,0xe27b28b98b98b61f,0xe266f2e29b0e29b1,0xe2ba2df0e29c2df0,0x5e9b1e29b0e20200,0x1c5e2daf4e29b1e2,0xf3e2f62df1cf72df,0xb9b922025201e20b,0x8b8b98b2e28b8b98,0x1e282898b88b52f9,0x2fb2df3e29b0e29b,0x1e209f22492df0e,0xe29b250e202fc2df,0x9b1e289b9b81e9b1,0xe2242df4e2eaf2e2,0x3e28052df382df83,0x190df21f0e2482df,0x58b07190df8b9b8b,0x75cf0f021f5056df,0x1f356df8b1c72275,0x74b21f8b4b8b80f2,0xdfbb9b9b190df1e,0xdf22190df79b719,0xdf4c9b190df1c719,0xdf24b3d9b4b9b190,0x4f72190df9b9b190,0xbc82df70e2860df3,0xdf4bf32df7ac2df4,0x2df0092dfeb22a82,0x92df225206f2070d,0xf4b2e27272234f72,0x1ce82df24b1cd82d,0xf24b192dff82df22,0xf8b9b8be6fac162d,0xac5d66df58b07e6,0xc2c722c27575cd3f,0x88be2faca76df8ba,0xf9b9be6f1e78ac8b,0xfd72dfe6fbbd1fe6,0xf7e6f22e6f79b7fa,0xb9be6f89be6f9be6,0xe6f9b9be6f28e6fc,0xdfc82df7cbf28f72,0x82df68f72c2df692,0xf0a92dfeb2e21bf1,0x2752982df2071d2d,0x92df0e2b62df716f,0x82c0e22c0e228f7f,0xf152df792df592df,0x22c5f892df28252d,0x2dfc92dfb92df2bf,0xf262df2132df8d9,0xc4b3cfbccbcb3cf9,0x6f6df5bc084b90fb,0xbc1c585c75f090f5,0xbc81c81f90f8f6df,0xf84b3dcb4b1e890f,0x1c9b83cfcb9bcb3c,0x3cf8cb3cf4ccb3cf,0xfcb3cf8c83cfcbcb,0x24bc82df8cb3cf3c,0x4b26f4b28e62df4b,0x87af4b4b592df81c,0xbaf1c8c4bea2df4b,0x2df2874f072df89d,0xc082d2df02b2dffa,0x2dfda2df52c72df8,0x72df8baf1c88f4b,0xb2df88c1c0b2df1c,0xb6362df8c83b2df1,0x68b661e28b8b68b9,0x68b65200e202691f,0x9b669b9b3e27b28b,0x29b1e22e9b2e29b2,0x6e216f5e2292df0e,0xe26dcf626f2860df,0xdf1e21c2df0c2df3,0x220252e2e52dfd52,0xe23c2df1e2b22df0,0xb91e28b8b98b9b90,0x4b0b0b98b62f98b8,0x9b2e27b25200e202,0x2e29b24b0b0b4b1e,0x2f92df4e29b1e29b,0x7b2df24b0b0b4b8e,0xe2cbf2e2872df2e2,0x51f6220203e2b1f0,0x66fb6fb651ffb6fb,0xfb60b66b3f6527df,0x1f0d0dfb56065606,0xf0b0b51f51f662e5,0x9b51f51f69b60e51,0x66d82df0b1e51f0b,0xdf0b0b792dff72df,0x6263a2df2a2df382,0xcc2df0b2582dff5f,0xf4b2dfda2df0b77f,0xf74f678f648f0b88,0x48f9d0b6a7f60b78,0x58f0b0bdc2df0b0b,0xe052e02600b0620b,0x205e9b1e200fe055,0x205e29b2e09b2e0,0xcc2dfea2df022e05,0xf022e0372df852df,0x22e0972df2e09b2d,0x55e0caf2e05c2df0,0x5c0e05de0554e0,0xf9b66941df9b229b,0x509b941df9b941d,0x82df9b2e0941df2e,0x2742df2892df262e,0xdf22e06a2df052e0,0x23e0506952df60b2,0x2df2e06c2df053e0,0xb02fe053e055e066,0xf9b70f9b70f9b229,0xf052e0509b0b0b70,0x2df2f82df9b2e070,0x8f0b2c92df2bf2c6,0xf07a2df052e05023,0xdf782df022e09a2d,0xe050472df0b0b1b2,0xa72df2e0ab2df052,0xf2e0205050e05050,0xdf50505070f50570,0x550550572f0627,0xf70f00be70f5005,0xd62df3c2df192df7,0xb1fd92dfb92df0bf,0x2df482dfa42df82f,0xdf682df00aa2df8a,0xecfdc2df3b2df882,0x72df00bb2df672df,0xdf60e1ab15b10e5b,0xb122b1ea7df113b7,0x1b2b2bab61610b10,0x2b11414114b6ab0b,0xb1660e12b118d2df,0xb7762b0b2b0b3bf2,0xe41b0e41b0e460b2,0x40400e4144d27df2,0x661b1e400e454042,0x41e71b73e1b1e11b,0x60b13bf1e15e416e,0x75e17d2df2e76b7f,0x181df2b5b2bf5f2e,0xb7df62b12bed6df1,0xb02b2bfa7df2b2b5,0xdf62b2b0d62b2ba2,0xb9b2b2b181dfd87,0xb622b2ebfb6181df,0x2b220e2b662b60e2,0xb62b556a32df0b2b,0x2336b0e31b0e3660,0xe3677df2e3eb7df,0xc01e355330323030,0xe212b2b11e312215,0x211211e33e6b26b1,0x2121be3212121211,0xe31b0e33e22b12b1,0x312e30c6df4331b0,0x1e3553303230300e,0xb11b1e11e31e45c0,0x39e41e31e71b73e1,0x334f32df2e75e1be,0xb13314140e3df2b1,0x3df2a3df1311ab15,0x810b10b0e13311eb,0xf12b4ab2b1b2b4b1,0xb212b114411743d,0xdf4b2b0e72b2b22b,0xbabab0b12b2b1433,0xb112b3e14e2df114,0x12b12b12b12e2df4,0xdf0f2df2b10b0b2b,0x122b3bf15e3df753,0x1ac0dfab1abac0df,0xdf8e2df140f4e2df,0xdf7c3bf13a3dfde2,0xb4b14b10b10b17e2,0xc0dfad2babac0df2,0x22b2ee2df6e2df1a,0x3df0b2b0e15e2df1,0x59f4b2b0b11f2b04,0xc1abab1ae2dffb2b,0xabac0df0babadab7,0xf59f0bac0dfac0df,0xdf1ab59f4b4bac0d,0x10b1be2df17c19e2,0xb7cce2df0b4b14b,0xe2df59f4b59f4b7c,0x42dffb0b59f4b0b3,0x21004914df214140,0x1404df0e1ab15b12,0x10a04df01e1204df,0xf124ab21b2015022,0xf2033df24411843d,0x2772211a6f12523d,0xabab22b1333df4b2,0xf4b22f2df2b4e14b,0x2df4b0e211211f2d,0x424d85df20b42414,0x6320b9b0b3b0b0e2,0x21b205502000e236,0xf24422943df2249b,0x122c33df2b21b80d,0xbd23df8b22771e21,0xf0e20b8b9b9b20b9,0xdf8b2d5f220b6f2d,0x8b2e27f2df20b5f2,0x2df76e4dfaf2df07,0x3b73bbba2f70fccd,0xdf3712fb8f7a2fbb,0x5df455df413df703,0x3df303df7d2df768,0x89f4bf4bd45df340,0x5a03df070c03df57,0x7a2fa2fbbbba2ffc,0x3df4b1e7fc003df,0xc203df4bfc113df9,0x83ffc833dfd03dff,0x2fa2f7bbbb7603df,0xa2f4bbba2fa2fbba,0xba2fa2f4ba2fecbb,0x7803df7bba2fa2fb,0x4b4bf4bb8f7bf2df,0xf7e03df7a8fcf2df,0xb03df103df4bef2d,0x3df4b3e2df2e2df,0xdf4b5f2dfe5fc8f5,0x2df6af4b313df013,0x41b41b4fc5df241f,0x424241434db5df34,0x1e10e421b21b2747,0x23df722773e21212,0xe42471b1b21b1243,0xbf2df777c1244212,0xfe4c16df14422127,0x3df2e14141b2e101,0x21e1b1e44e1211e1,0xe2ae41e71b721b1e,0xf0e13e2cf2df2e72,0x5df145b14114d16d,0x14142141142e146d,0x11b5b1ba5e10e46e,0x75b825b5b1b5b21e,0x782a813df21e1887,0xf8287286e1a8f878,0xb41b4c26df24242d,0xe5df4fe5df42c441,0x20450240400e414d,0xdf2133df2421b21b,0x441e1e33df121d13,0x21b1223df7227722,0x120e42410e471b1b,0x2115bf21ef2df70b,0x96df4450e41b2e42,0xe1b7e42c2e412e4a,0xe71b73e1b11b1e11,0x4e2df1e19e413e41,0x11b8f2e70bae8fa1,0xb2e128f2e74e136f,0xab01fe19f6df5e1a,0xbab5babab5babab1,0xb88ab4b5babab5ba,0xdf0e159f02fe15b4,0x7cf8f7c7e17bf143,0xf4b84b84b4b6f2df,0xaf4b84b84b4b103d,0xf117df0e41b41b47,0x11e4117df334d27d,0x7474217df4317df4,0x4416e471e1b13e1b,0x3f933df21217c1e1,0x713df7613df2e72e,0xf723df7e2df17c11,0xf403df7303df7743,0xb3b0b542df71623d,0x827df20b3342a9b0,0x230b817df0e32424,0xb29b1b205502000e,0x2a24248b9b9b20b9,0x22f33df2b2135f1e,0x513df8b22771e211,0xdf8b0e2823df0b7c,0xdf441b41b41e2503,0x17df4117df3e4a96,0x927df4a27df41431,0xe471e1b13e1b7474,0xe2df18e2df114416,0x703df7704f643dfd,0xf1fe2df1e1413df7,0x922dfa33df210f2d,0xb48af71f23df1e72,0xf24346394f441b41,0x427474242414a47d,0x471b1b21b11b221b,0xe2df14410e42420e,0xdf121e17803df779,0x4221227271e210f2,0x4927df42c441b41b,0xe420e402414217df,0x1b221b1b21b17451,0xdf20b13e410e471b,0x1a03df72ed2df633,0xd33df22e1e33df21,0x1e2df72277224411,0x7df61311ab15b122,0x133411617df3113b,0xb1677df2b141422b,0xb2bab2b161810b10,0x141e14babab0b1b2,0x12b11913df2b1414,0xb59f2b1b03df4b0e,0xb2b774b20b2b212,0xa27df0e41b41b40b,0x242001e414317df4,0x410e475e1b104702,0xbe3fa33df0b0b13e,0x1243df0b1c03df70,0x41e70b7441e1221e,0xdf4b27df0e41b41b,0xf24200400e414417,0x1b21b1420450877d,0x410e42471b1b221b,0x2ebbe2df1422421e,0x343df21e03df7eb2,0x272722441e1221e1,0x8fca0df3b3bca0df,0x4b7df6643df341fe,0xe2717df3723df6,0xa33df4fd2df420,0x7df977df533df004,0xf1b2eca0df0550a7,0xb80dfca0df1bca0d,0x8f2424813df22e8f,0x2f3f2823dfce2dff,0x33df9c8fb80df90e,0x33df12f2df98bf9b,0xf2df3f2df2b12b12,0x80dfb80dff3f35f4,0xdffcb80df742dfb,0x5b183ffcc9f0e7b8,0x17df1c27df0e1ab1,0x14145210e01e15,0x12b2b10150551004,0x4bab1b2b2babab0b,0x2b1414142e136f11,0xbb33df12b2b16bf,0x4b8f2df2b2ba23df,0xb12b12122e1013df,0x774b82f4b0e0b112,0xe11e1b9e451ae42b,0x41e71b721b1e2121,0xe71e2121e15e413e,0xab13e24e12114bf2,0xf23df1c0f36f1ab1,0x1243df0b21623df1,0xdf2b10e212d33df2,0xdf1221914b155e33,0xdf2ab6c0dfab6c0,0xf6c0df26c0df996c,0x9ab6c0df2b2b6c0d,0x1219a6f4b4b6c0df,0xdf15bf21343df212,0x22121d8f22122123,0xb23df7f2df298bf9,0xf2df11f2b2bc23df,0x1313df94ba6f4b99,0xf38f92a6f9a6f20e,0xe42b92b9a42dfa6,0x430e42431e420e42,0x4240400e410e4140,0xe1b0e424400e4240,0x1b521b1e211b1e11,0x422e412e422e41e5,0xdf2e51e21e10e424,0xb3233e24e1211d43,0xb222b003e24df2b2,0xe22b1221df2b5b2,0xb22b2b11ef3df12b,0x52b0222b0b04df02,0x2b5b2b704df02b0e,0xb312bd93df1221df,0x32b2bfb3df4a3df2,0x2b9d82b2b112b2b3,0x2b221dfca3dffb2b,0xdffb221df221df0b,0xf2b10bc53df2bb53,0xdffb0bd53df1953d,0xe0b2bfb0b12b1a53,0x1b3474df139affb0,0x34433a64df1333b3,0x3773323564df310e,0x1333b15b1364df63,0x113bf0e1163df113,0x13b4b1810b10b3df,0xdf1133132e3b13b3,0x33363df10e311263,0x5df13c42df4b334b,0xf94df1335b35b3e8,0xc3894df310e31133,0x5b1794df63388339,0x11b3df10e32e15b1,0xb5b135b5b381810b,0xe31e1311380e5b15,0x330b3b63df39bf11,0x963df1463df83388,0xd42df86181953df1,0x5fe3095df984df33,0x63df13b5b15b3b10,0xf139bf3783df0e11,0xb5b1616146f1763d,0xb3b3b5b3b3b1e313,0x3df11e363b883b65,0x67e36181563df186,0x73df1aaf681c1df8,0xb5b35b5b3295df18,0x19bf0e13d63df135,0x63df830e830b30b3,0x83e5bde10e35e18a,0x2df2e802fe11e85b,0x3b33b3995df0b3f4,0xe39b4dfeb332233,0x335530230300e36,0xdf13b5b5b0b0c4df,0x312b2b130b10be93,0x3dffb0b89d80b0b3,0x63df0e3b0b0b3b0a,0xb1e30b30b0e30be,0x64f64f3360b0b60b,0x5df1e33b0e33b0e3,0xfd25df1e3785dfb3,0x30300e30d2e3e25d,0x9d3dbeddbed3e3b5,0x2b3dfdbedaeddba3,0x3b1e31e3bdbd9fed,0xfa1e33e3ba1e3ba3,0xdf2e2df573df373d,0x5f673df473dfa3e2,0xe3463df3e3273dfa,0xf1aa53dfa773dfa1,0x121a45b1b1bae16d,0x787882a921a0e141,0x3115b15b13d5df8a,0xb13b3df140f1131a,0x1a81e5b15b181810,0x52df8a811a10b3e,0x30b3026df0b0b323,0x4121df1b1b0b220b,0xb118e5df40b0e20b,0xb0e50b020020b0,0x121df5b5b0b1f5df,0xf5a3df0b37a0df0b,0xf2b0b1330b0b0c3d,0x11693df10b2bcb3d,0x93dffb0b89d80b0b,0xf121df0b0b121dfb,0x3df0bc73dffb121d,0xfbfb0b10b10b0bd7,0x273dffb1563df0b1,0x6df1a5b1b1ba1e0b,0x114411796df1a4fd,0xa0e7882a386df21a,0xf15b3b15b1286df8,0x5b15b5b15b11a73d,0xb3df1e131a31180e,0x1483df0b119b3df4,0x2e1a683df8119d81,0x811a0e10b114e2df,0x181b53df1293df1a,0xca5b92fa152df88,0xf1176dfc93dfa92f,0xa896df2493dfa83d,0xe83dfa0e1883df12,0x8ac83dfbcfa096df,0x92f1d83df40f840f,0xf973df92f5b92f5b,0x92fab5b92f11b73d,0xf5b92f92fa0c5ba1,0xf8892fcb5b92f92,0xdfa159f4e2df15b4,0xf83df1a163df18a3,0x383df283df1393df,0x3df1583df8140f81,0xf1a263df1593dfb8,0xfc73df1093df983d,0xa193dfa4b181d73d,0xdf40f840f8ae63df,0xdf40f840f840f373,0x11e32133b31b3252,0x34b6df313e36b6df,0x13b6df4b337733eb,0x2e3b113b3b113b5b,0x113bf0e140f113e3,0x1e34b1810b15b3df,0x15e2df0e1883df11,0x34b14b10b1893df1,0xb0e3352df4b3310e,0x7df6b6df333b0e31,0x6df0e3ab6df2e3eb,0xdf71e38b6df0e3bb,0x9b6df9a0df1e39a0,0x2b2b3b11e313b3b1,0x33e3b0b1e3b0b13b,0x14d2df11883df11e,0x34b14b10b1793df1,0x12b12b12b17e313e,0xffb0b9a0df4b0b2b,0xb343ab1b1b0b452d,0xb0e413130e6df10,0x200210b11441121,0x5b16c6df00b0e50b,0x114babab0b0b11ab,0x8110b2e1319a3df3,0x3df11183df4b119d,0x10b14b0e10b0e198,0xb34b0e0b473df4b1,0x4136b6df14e33b36,0x7b3323932e6df0e3,0x5b2e3b1e6df9337b,0xa83df3e33e3b5b3b,0xf2b6e2df2b493dfa,0xbb5f1c3df0baee2d,0xdf1e345fdbdb45f0,0x2b553df2b40f1a83,0x97f6b3df0b1753df,0x5f3310e3ed88ed0b,0x356e35b2e3552df4,0xb1e11e31e188e313,0x11e31e85b83e5b15,0xaf2e85e19e3133be,0xdf43322333b31b3b,0x33239363110e37b6,0xb0e3b957df6337b7,0xf0e31333e3b5b3b5,0xa9e2df593dfab83d,0xdf341df0e310e313,0x653df2b7a3df16a3,0xf7b3df0b1753df2b,0x41dfed88ed0bc22d,0xe121a15ba5badcf3,0x8020021a287df1a3,0x15b5b1f57df0a0e5,0x1a113a33e181e5b1,0x8119d8112b0e1a81,0x30b880e10b1063df,0x6dfeb3322333b33b,0xb0e300b30b0e38b,0x3bb67dffb33552e3,0xe3b0b5b3b5b0b0b,0xb1fa3df10bc83df,0xe2b12b15e30b0e3,0xdffb0b89d80b0b33,0xe33b0e3fb0e0b353,0x9b7df1e6df1e33b0,0x2e39b6df3b6df1e3,0x300e359d33377df,0x3ba1e31e3bb67df3,0xe3b0b3e3ba3b2b2b,0x2b2bd83dfa1e30b1,0xbeddbdbedaae2df,0x3df3e30b87fea3df,0xba2ba2ba2ba7e3a6,0x32dffb8b3dfdb0b2,0x212b4ab2b1b2b0b9,0x212b34312b0e1411,0x2b2b22b0b20e1313,0x12b1277df92b77b7,0x4e14babab0b12b2b,0xf4b0e132b313112b,0x12b12b159f11573d,0x33b35b30b0b2b12b,0xdf133ab7df2e6df3,0xd8330b30b3133ab6,0xaa2b2ba377df6330,0x2b2ba0e3b0ba2b2b,0x1139bf11e3a12b1a,0xba2ba2b62ba2ba33,0xb30b0b2b82ba2ba2,0xdf33bb7df9333b33,0x1e30b0e3bb6df4b6,0x33dcfb3020b30b00,0x3b5b0b3b0b0b3b00,0xdf10be83df3b3b5b,0x2b5e30b0e30b16b3,0xfb0e0b332b12b12b,0x32dffb0b89d80b0b,0x4ea0df1b1bea0df9,0xdf4893df0e21c3df,0x24e0dfdb3df11db6,0x3006b3df3eb3200,0xdf0d67dfebda3df0,0xdf00ea3df0e57a0,0xdf5bea0df5b2eea,0xe2df093df7a0dfea,0xfdb3df10e0b10b1b,0x63df37b3df31863d,0xab3df673df7a0dff,0xba3dfaa3df1c53df,0x1f53dfe53df2b12b,0xd88ed852df7a0df1,0x3cb7df2333b33b3e,0x360e3eb6df5b6df3,0x7dfe67df3200300e,0xe3b33b00335530f6,0x63df33b3b5b3b5b2,0xb3df1ce2df193df3,0x3b63df0e3e73df17,0xfa91df0e30b30b0e,0x32b12b1d53dfbb3d,0xfed6952dfa91df63,0xd9fed93f89d8a91d,0xf22b1e11df2b5b2b,0xb11fb6df12b2db7d,0x323522b0e02b22b2,0xe52b0552b003002b,0xdf0b2be11df002b0,0xdf5b2b2be11dfe11,0xb3df2b293dffbe11,0xdf12ba93df2b10ba,0x3df2b1083df2bf73,0x2b32b30bbb3df196,0x3dffb173df2babf3,0xb11fb1e2b10b177,0xe32b82bfbecffb0e,0xba1e31e3b7e350dc,0xb1e3b0ba3b2b2b3,0xb993dfa1e361e3b6,0x3fdb3df0ba3bf2b2,0xe39bf336dbdb60b2,0xdb62b62b62ba2ba7,0x6b0e348f60bdb1df,0xc6df6b6df333b0e3,0xb7df0e3ab7df2e30,0x1e345f7b1e320e3b,0xa1e31e3b9b7df45f,0xb1e3b0ba3b2b2b3b,0x2b493dfa1e33e3b0,0xf2c3df0ba853df2b,0x45fdbdb45f0b802d,0xba2ba7e3d63df3e3,0xb45fdb0b2ba2ba2,0x33b0e31b0e301ffb,0xe30d301e340e320e,0x553303230300e310,0xe35b3312215c01e3,0xb0e5213b5b5b3b10,0x2e1311e31e53b523,0x322e312e32121212,0x525525151215154e,0xdf30e246b1b1b6b5,0xe20e1346394f46d3,0x2e6b226b6b267763,0xf1e213d3df10e6b2,0xdf112e27d3df6d3d,0xdf7b7b6653df6ad3,0x11e2ed3df127bdc3,0x7b7b62e27b27b2e2,0xf7d3df2e21e6b226,0xd3df2ad3df66653d,0x67b7b61e2847df2e,0xe26b26b666b6b2e2,0x261e6b626b1e26b2,0xe2bc3dfde24d3df2,0x7bec3df667b67b62,0xf2b5e27b0e27b6e2,0xd0fd0f1b2b1b6bd0,0x32eb7df26e3df241,0xfcd3df32b48d3df1,0x2b00b2e23141d27d,0x10fb52b57b02b220,0xf16bd0f6bd0f122,0xf26b1d0f2b6b2bd,0x6bd0f6c2d0f9b6bd,0xd3df121216bd0f7b,0xdf1219d3df8d3df5,0x2121211d3df210f2,0xb1e3df2bbd3df121,0x3df2cc3df1753df2,0x19f7b19f2b12dffd,0xdf2b21fc3df19f7b,0xb19f122332df14e3,0x9f7b219f2b7b17b2,0x6b6bd0fd52df8b21,0xf27e3df20f2dfd0f,0xdf753df9d3df5d3d,0xdf2bd3df6d2dfdd3,0x9f7b7b19f232f2e3,0xbd0f6bd0f6b226b1,0xf6c2d0f9b6bd0f26,0x2d3df6bd0f7b6bd0,0x227b27b2e2bc3df2,0x7b19f2c12df3e3df,0x7b20d3df19f7b19f,0x12441e52df8b219f,0xb21b2441212574df,0x2634411b64df124a,0x64df62277220e123,0xf03e120e1ab15b11,0xab1201502210c04d,0x20e14babab2ab1ab,0x219e3df4b253f1e1,0x5df19cfcf4b0e211,0x19c36631e11e5bc9,0xb1594df69c1e860e,0x10102e12b2e15b15,0x181e5b15b5b01502,0x89cce3df1953df1e,0x9c88119c18be3df8,0xfbe4df5500062df8,0x3b0e55c05055d95d,0xe5c35df0e5f6f0e5,0xe5555df535825df0,0xf08df6f00e50e030,0xe5fe3df08b0f6ff6,0x502f3df03f3df00,0xd8b8bdd0d2f5fd05,0xdf6ff6f8df6ff6f8,0xdf6ff6f8df6ff6f8,0xdf8bc1f5f6f00558,0xf2df8b0f3df8b9e3,0x3df5505f3df058b1,0xe3dfa53df4f3df1f,0xf0e01e506f3df05b,0x12331ab21b20432d,0x34114331212a66df,0x277220e1232456df,0x211ab5b1656df4b2,0xe14babab2ab1abab,0x2210d04df03e120,0x1e121bf3df011551,0x21121c1f4b2cf3df,0x25b21b2162df4b0e,0x242c1214414e6df1,0x2211c0f12a2b76df,0x9b15b1086df82277,0xb25b12118f3df15b,0x3df1504df0e185b5,0x2210e04df01e19f,0x25e12af3df011551,0xf82df3dfb53df12c,0x62df80e211210f3d,0x37df18c1e11e5b2,0xe80e18c38caf6df3,0xb15b5b1df6df88c2,0xe12b6e181e5b15b5,0x155102210f04df01,0xf0e1104df7f3df01,0xc181f3df888c004d,0xb362df88c0e80e18,0x5e6df1d11df2b5b2,0x2b2b5b7df62b312b,0x2b03322b2bd07df3,0x11767df2b2b22b20,0x67df62b2b0d82b2b,0xb2bd11df2bd11df9,0xbd11dfd11df0b5b2,0x4df0b804df2121f,0xfb0b904df0e12b11,0xb0b12b12b2b4f3df,0x5502b32df02b0222,0x19b2e258ffb0e0b0,0x200e10e01e241224,0xab9bab9b1221200e,0x2009b219babab9b1,0x21e1212100e59b02,0x53df804df101200e,0xe50de3df202021c,0x1502100115f3df0,0xe22cf5255220e050,0x367df550e0352532,0xcf9b229b05025500,0x9b2cf2cf9b2cf9b2,0x2cf2cf9b2cf2cf,0x3df00e52cf09b2cf,0x2df2df3df253f2cf,0x52022020ff3df22f,0xd53df904df004df0,0xdf00e5000e2ce3df,0x3df1001604df06f3,0x542f00505005508e,0xb42246b1b1b6bd2f,0x200c07dfeb137dfe,0x26b6b1e01012e020,0xe01226b06b006b0,0xebe53df514df02,0xdf2bbe0122e07beb,0xdf4d1b2b1b6b0b0,0x14df32b411e2410b,0x4df9d2df2b237df8,0xb00111e0220e0371,0xb0df12210052b57,0xb0b0df16b0b0df6b,0xb0df210b0df2b2,0xb6b0b0df020b0df0,0x11211212100b0df7,0xb614df1012020012,0x7b020021f53df2b2,0xe01414df07b871df,0x871df0e012b021,0xfd2dfbd3b3bbdcaf,0x3df0032539a6df22,0xc010c24df2e0508e,0xd00bd00ebd1e050d,0xdf3f2df324dfdc0b,0x24df66024df00624,0x3df3e0dc000b0e09,0x3e0dfee0c24df8e,0xb2b1bbdbd2bccf0e,0x2b2724df42bbdbd1,0x5a24df32b4524df2,0x22b0e03824df22b,0x553e0dffb0010b1e,0x2b7ebd5c063f052b,0xbbd00bd0bbdbd2b,0xf124df0bdfbfbbd0,0xdfe14dfa14dfb24d,0xf2df2b2b424df224,0xbfb00b000bf14df4,0x2bf24df2b824df0f,0xb000bc14dfb14df,0xd14df0fb3e0dffb0,0xe0fb2b002b1e00b,0x2df003e0df03e0df,0x2055055c03e0df66,0x500105055c055010,0xdf5b911df1221050,0xf5b5b911df15b911,0x12911df00521911d,0xf434df12002e1212,0x534df0120021063d,0x2e15b0e11b0e1520,0xe1847df0e1837df,0x1e100e1510121010,0x5b625b1e21e1a66a,0x86861e202fe160e8,0xe43e25e18734df66,0x4846df1b1e41d1b1,0xdf01e4144f47df2e,0x45544045244045a7,0x1b661b1b1e45c01e,0x41e71b73e1b1e11b,0x76a6a1163df1e1de,0x68f2e75e1f34df2e,0xe2004ec4df26424,0xdf60b622339b63b6,0xe201c4df062eb4,0x64df2249b21b2055,0x312264df1624422c,0x3b2e54df62277223,0x2eb32238b69b269b,0x761e2144df662323,0x3b3b5cf706576d60,0x44df60e35cfbb3b7,0x65df4bf34df776ff,0x57655df4b7d2df7c,0xf65944df070b44df,0x44df75cf5cf63b5c,0xe7544df76054df7,0xfc44df64b6a44df6,0x3b3b7844dfb0f6bb,0xb35cf665cf33b7bb,0xf3b5cf5cf3bec3b4,0x3f44df6333b5cf5c,0xb74b644df73244df,0x4df7d44df7344df4,0x44df4b6363636344,0x4936df349e3df4be,0x424141434331b41b,0xe3431b31b374742,0xdf73377332323131,0x1b231b1b34224d54,0x42414142340e371b,0x7332323131324242,0xdf24422244df7337,0x2237ae40e31e4a36,0x3232313134241b23,0x1b1e21e11e422322,0xe25e12ae41e71b72,0x3b4c36df3954df33,0xf414143233b1b41b,0xe31b33747424254d,0x1b3b213b1b1be318,0xce363b773b623b3b,0x17121354df1d91df,0xe1daf62d91df726,0x114114211ab14114,0xe11b0e1414214114,0xbaba5e10e430e131,0xb1bab21e11babab1,0xe11b4b77ab4b2aba,0x4b74b7a2a454df21,0xf4b24b725e1344df,0x41b41b4246df24ea,0x204502004141420e,0xdf1213263421b21b,0xf7227722441e1964,0x71b1b21b1b42c54d,0x4df720e4241420e4,0x353431b2e4221144,0x131b4e31b339e434,0x15e31e71b73e1b1e,0xe434f2e75e106fe3,0x430e40c6df1e41b2,0x3e42c6e410e494f4,0x1e13e1b1e4b2f41b,0x4341e71b73e1b11b,0x63df1e19e414432e,0xdf2e7ebaa54dfa12,0x2e74e1b54df11644,0xdf3eb331e3bb62df,0x2002a0b0ba32357,0x23b333b1b33b2055,0xe32a332334230e3b,0x3377332313464df0,0x1b4221e323154df6,0xe4141402420e41b4,0xb21b1b427451e420,0x4320e471b1b221b1,0x44df72623634411e,0x4df7227722441e19,0x31b41b4227721104,0x427474242414140e,0x61b21b221b1b661b,0xe22e140e32344347,0x121e1f44df762e71,0x10e27271e21bc3df,0xa7df0e16133ab15b,0x22b1414537df0e1e,0xf87df1837df61414,0x6ab6ab13b61610b1,0x1131134b6abab1b6,0x1313554df6141414,0x2df62331e6d7f60e,0x1b41b464b67762c3,0x242001e4141420e4,0xe476e1b41b04702,0x2366431e414254df,0x1e7443e1b44df763,0x420e41b41b41e7eb,0x50a37df242004141,0xb221b1b21b1b4204,0x2420e41420e471b1,0x43e1d44df7632342,0xb11df63b62727224,0x437df6a67df62233,0x40024245260e062,0x11df3b3b05505560,0xf61b660eb11df6b,0x4454dfa54df32235,0x63df6654df624246,0xf864df1e60e23233,0x50f633a14df16153,0xb15b1b0f660e71e6,0x145210e03e120e1a,0x7dfc37df10040014,0xb1b2eab1ab0150d3,0x1354df0e14bab1ba,0xf1414141e1b54df1,0xdf864df854df754d,0xe1e44df4b6363144,0xbc62df4b4b112120,0x4526e46776d62df4,0x11e21b20e42447ae,0x441e71b721b1e21e,0x5e2121e15e412e42,0xe320e420e43e25e1,0x10e410e433442401,0xe42404240400e4,0x21e131b1b30e4244,0x344331e51b521b1e,0x30e424422e412e43,0x64df535532323131,0xb0e41b0e43e25e1e,0xe410e43344242e31,0xe45404240400e410,0x131e1b30e41b4400,0x31e71b73e1b11b1e,0x13135e412e433443,0xdf73773eb3274df3,0x21e62df2e75e1174,0xb62260013e4df661,0x3366eb226251df63,0x55022602c4df062,0x6094df1251df65b6,0x6d94df694df61661,0x94df0e680e633116,0xf6251df9c6251df2,0x6e7f9c3630b36350,0xc69c874df774df1e,0x6cf606566d600e69,0x4df66cfcb3b63b3b,0xb734df6145df4bf3,0xe30d784df6415df4,0xf74df060184df560,0xf66cf6cf63b6cf65,0x84df68864b6b74d,0x4df6c74df86584df,0xe74dfe0f6a94df28,0xcf666cf33bec3b4b,0x3b6cf6cf8cb3b836,0x6684df633b6cf6cf,0xdf4b84b4b8974df3,0x4df633a74df4b384,0x6d74df3463df3378,0xdf8484df8774df63,0x3b11b1f36df31be3,0x917121910e314114,0xf31310e3133b35b3,0xdf63388339c3b94d,0x331332e3b33b1194,0x4df4b1e3a84df331,0xdf9c1e1f62df4b97,0x14ab11b1221e1046,0x102f5df01e10b141,0x9cab5b5bab015022,0xe1e94df19c136631,0xbf84df69c0e84b63,0x14b0e19c0e14b2ea,0xa74df4b4b1563df1,0x3e15b2e19c4b114b,0x35b5e39e13135313,0xe15e360e85b63e5b,0x72df60e86808fe35,0xdf3aeb22a3ba3ba0,0x3055020020e3a387,0x494df32e3b333b5b,0x63388336313a1e31,0xd2e39c0e3a3884df,0x5b15b19c9cd74df7,0xe19c2e109c10b2e1,0x63633e186e5b8151,0x8f74df8866146f11,0x674df69c1e862e13,0x11b1172df69c8611,0x61566df4112114ab,0x3d27df61e1221441,0xb6ab13b617121913,0x31314b6abab5b66a,0x1e615f613131e10e,0x1cc3df161e1684df,0xb164b2e6d22df69c,0x97df10e31e15b15,0xba66aa66a61610b1,0x9bf131135e1865b5,0x3784df0e681e6a6a,0x5b15b1682e6a6a0e,0x19c003e1097df2e1,0xf5e186e5b018029c,0x4df886363661763d,0x72df860e131e1818,0xb11b16886572df62,0xdf1666df4112114a,0x1e12210e01e14e0,0x150e27dfeb10010,0xe14bab5bab5b2eab,0x631863df119c19c0,0x5e14b384df4b4b63,0xf63b66886372df4b,0x3366466df226c11d,0x10061215260e062,0xdf6c11df05505560,0xdf650f65b660ec11,0xdf363b84df161a84,0xfc94df4e639c3b63,0xf6b14df16161ce3d,0xe682e650f633c14d,0x12b2e15b15b1e0f0,0x7dff27df1200102e,0x84e5b10e5b015003,0xf11d84dfc84df7e1,0x3874dfc94df1963d,0x9c0e18484df88636,0xf8472df8811819c1,0xe150dae16886672d,0x63e5ba5b2b2b5bad,0xe19bf00fe160e85b,0x682b62b862ba2ba5,0xb0e11b0e178f60e8,0xe3110d10342e1415,0xe15101210100e12,0xe15b1135b5b31e10,0x131e55b525b0e520,0x32353133133be131,0x2e122e11a4df5355,0xb0e11b0e15525525,0x3142e121132e141a,0xe15101210100e1,0x1e16bab66abab1e1,0xb6bab62abab6bab2,0x623af6208fe164b7,0xe14b6a4df664b64b,0x500872df624b7b25,0xb0e55c050556d6d5,0x45df0e57b0df0e53,0xf0e50e0315df0e53,0xe3c45df0e5f65d,0xdf7b0df03b7b0df,0xf00e58a4df08b07b,0xa4df00ba4df0ca4d,0xb3bdd50504c4df5d,0x7b0df667b0df33b8,0x53b7b0df3b7b0df3,0xb368b6357b0df005,0x58b5f2df8b9a4df8,0x74df636aa4df3500,0xea4df05030e0337,0x4ce6df323b21b255,0x23312756df132422,0xb3b3256df8b22772,0x3230e3b23b323b33,0x3020033b4df30b0e,0x321e324b4df03355,0xb21b261e25b4df1e,0x41e29e6dfeb24429,0x2141f242c0e24424,0xe21122c86df186df,0x3beb976df8b22771,0xb3b0b4dfeb9b9beb,0x20b8b9b9b29b9b2e,0x5c4df0eb0e23663,0xb4df0eb0e5eb00e2,0x6b4df0e20b22eb22,0x9a4df8b2a22e63df,0x8b2e28b4df27b4df,0x8cde6df13b5b5b3b,0x6df138cf67df38c1,0x8c0e88c8c3318cef,0x3b333b3b37f6dfbc,0xf2df6b4df3eb234e,0x2306c4df03360e36,0xb3fa4df03355302,0xfaa4dfbc3e38c0e3,0x65b668c8c68ccb4d,0x16616ee6df1081df,0x7df162bfa7df2b6,0xdf6622b202b0112e,0x7df0e60d0e633127,0x1df0b3b66081df32,0xe630b3262ebfb608,0x260b0b33660b3630,0xb605502d32df0602,0xf227c0df52552660,0x1525120e0252fe6d,0xf05025500027df55,0xb7c0df9b229b427d,0xb0b7c0df9b7c0df9,0xf007c0df7c0df9b0,0xe57c0df09b7c0d,0xb4df2144df25b4df,0xf27f2df0b28b4df7,0xb4df200bb4dfab4d,0xdf0b0bcb4df05201,0xa4df3003db4df874,0x500e2ea4df00e507,0x6b1b1b6b50e05005,0x1eb077df1004224,0xb026b6b1e030eb1e,0x20e00e26b06b006,0xeb2007b3e0eb0e,0x1b61b6b8cf65e0eb,0xe03eb1e2468cf4d,0x2df6177dfdc4df16,0x321e0221cc4df9d,0x8cf6b226b0056560,0xf6b8cf6b8cf668cf,0xf028cf008cf26b8c,0x2622eb08cf7b6b8c,0x7b2020022eb2eb2,0x1e026f63df6bc4df,0x2ac4df06771df602,0x7b0de3df20fc4df0,0x72df00771df0e07b,0x1001221cd5b5bcd9,0x4df2e0507a4df125,0xcd00ecd1e030fd,0x9f2dfad4dfdc0cd,0xcd4df0bd4df4d4df,0xb2b6d4df05d4df00,0xe0fd4df7a4df1e02,0x9c0e00e4df0e0dc4,0xcdcd61e0b72df4e0,0xdd4df46cdcd1b61b,0xdf160e048d4df262,0xe0263ed4df2651e4,0x3ecd0056560039c1,0x9ccd00cd9c3ecd66,0x67d4df0cddcdccd0,0x2e4df9d4df2d4df6,0x9c009c3d4df8f2df,0xe4df6ed4df0dcdc0,0x61e09c6173dfabf4,0xd4df06971df600,0xdcdc09c009c1d4df,0xa72df00971df0600,0x7b93e3b66f366f36,0xdf99a9dba37b397b,0xe33b0e3961f9eb5,0x3275df3e376f333b,0xb530300e3f35df0e,0x3b1e33b3b7b7b3b3,0xdf2e33e3ba3b3ba3,0x7b9abf2df7ba3244,0x8b2e3974df2e37b9,0x809b05df9088ba9a,0x9f2d9cb99f9ee4df,0x92f4df1e897b7b99,0x9f8952f95d5df998,0xf7b99fcb3b83bcb9,0x8755dfa3889f4f4d,0x12f0f4df83a734df,0xb7b99f4b59080958,0x9f0ccb99fa4b99f7,0xf9999f8b8cbcb8a9,0xdf4b3f4df7ba8b99,0xf4df7b0f4df8a344,0xf4df9a8fcf2df4b4,0xa8aa8fe4df7b97b1,0x5df5008b8988ba9,0xf0555c500346df5c,0xb0490df2d06c490d,0x4df0ef4df00e5907,0x3f5df5005df00df,0x490df0e53b1e505,0xe530e5855df5350e,0xdf1e5485df375df1,0xb7b6c0e5a25df925,0xf6c490df490df6c7,0x490df6c490df490d,0xdf00556c490df6c,0xb444df7b9f4df549,0x2df7bbf4dfaf4df7,0x5f0e055fe4df7bef,0x73dfff4dfcf4df00,0x5df055005a74df2,0x86f386f33e3b5501,0x21fdba373721fdb7,0xf21f856dfdb21fa,0x3b7333b33b0e3db8,0xba3b3ba33b1e371e,0x5df3e3860df333e3,0x300e3a05df0e347,0xa74b72e3015df353,0xa5e39f4df7e05df7,0xc05c5c0c1faf05df,0xf56df5c5c690df5,0xe75c00f56df5c0,0x5c0066df005c05c,0x7690df93b9690df7,0x7690df99690df73b,0x690df3cbb690dfdb,0xf690df4becbb4bbb,0xe0bb690df00690d,0x9d05df739576d937,0x5df9cd2df7575df,0x7215df97591e0579,0x4b900797979544df,0x4df00db4bdb115df,0x12facfe3df004b8a,0x15df0712f12fbbbb,0xae6df376df045df6,0xd05df75c934df0ac,0x15df81e7ac715df7,0xac915df8ac325dfc,0xfe2fac586dfd15df,0xf12f3bbb12f7a15d,0xe4dfce4df12fbbd1,0x712fbbbb12f73b7d,0x12f8a12f0cbb12fa,0xbb12f12f812fcbbb,0x7a2fb8f7bb12f12f,0x83af34df7f55dfa3,0xfe15df5799f0f4df,0x5df07085df0225d,0x5df7805df5605df7,0x4ba644df7625dfb1,0xf8b8f7725df425df,0x7f15df515df70f4d,0x815df8bf4dfaf4df,0xfa025dfa8373dfaa,0x8525df125df89a4d,0x6b0df00f3df532df,0x5006b0df6b0df0bb,0x5c500be6df5245df,0x35df00e5709055,0xdf53b0e50505004b,0xdf6b0df7997556b0,0xb6b0df6b0dfbb6b0,0xdf00554becbb4bb,0xe5165df5350e056b,0x4df0e5775df0e530,0x9515df797970e55f,0xe0235df01f4df97,0x4b473df135df4b55,0x5c05c5c050055005,0xf56df5c005c004cf,0x7b5c5cf56df5c5c,0xdf005c5c03f6df5c,0x7b7b4cf6c05c04f6,0x7b3b7b4cf6c6c4cf,0x3c6c4cfdb3b6c4cf,0xb6c4cf6c4cfdb4cf,0xdb0e08b4cf004cf8,0x54df744df885df7b,0xb003df7b715df7b0,0x6ddb57b3db7b0097,0xf7be35dfd35df37b,0x7b153df053df975d,0xfdb57b1e059ee4df,0xb008bb74dfdb445d,0xfdb4b3e3b8b008b8,0xdb83839d39d34b90,0xfff6dfdb90f890f,0x33b0e31e3bdb81f9,0x3b81e3b833b3e33b,0x174df3d55df0e33e,0x15df80e3745df1e3,0x5df4b8103df4b4b8,0x374f2e3cf4df4b54,0x4df53303185df01e,0xa4df6e3845df33ae,0x5c01f3df8645df8a,0x5c05c0790df5c05c,0xdf5c000e8a07df0e,0xc0b07df005c00a07,0x790df84beccb4b05,0xfa3b8790dfcb3bcb,0xf8a790df0ccb790d,0xdf8790dfcbcb790d,0xb790df00790df790,0x4be55df4bd05df8c,0x45dfaee4df8074df,0xdf4b4b915df8a4b9,0xa38df4df004b8203,0x45df0580e03a586d,0xdf8e4df00285df0a,0xb45dfa89e4df57e4,0x8ba4df00ac74df8a,0x3b03b3b02f3df1e0,0xf3170df3db08b03b,0x500a0db0353170d,0xe33b33b0e31e3b05,0x3b0055a3b3ba33b3,0x3e64df3065df0e35,0xa503df8ba0e38b1e,0x3b75df0e30e05005,0x4df2e35331a4df0e,0x2e05005330e030d7,0xe050000f4e0421df,0xfdb52e0503c99dd8,0xfdb421df3c3c421d,0x503c421df3c421d,0x9844df9db52e052e,0x52e09603df9a15df,0xe050e050e050e030,0xe74dfdbf45dfdb2,0xd63bd80df61e052e,0x96885df7b6d80df2,0x656067b7b6215df,0x6945df6265df66d6,0xb7b6c991f6b57df9,0xf66d80df33b3b7b3,0x63b6d80df6c3d80d,0x3bd80df3b3bd80df,0x3bd80df8b3bd80df,0x63015df33bd80df9,0x5dfb15df2e3f44df,0x3f4df7b803df7b62,0x44df860df67b97b9,0x3684df636745df3f,0x55df955df8b6368b,0x75df6c55dfb55dfa,0xfc3dfec3dfdc3dff,0x90659734df60d3df,0xbaa0df08b998b560,0x8b0aa0dfaa0df0c,0xdf5e65df5000e54b,0x365df0555c500c67,0x4b8b8b4b05050080,0xaaa0df0ccbaa0dfa,0xdf855aa0df53b0e5,0x558aa0dfcbcbaa0,0xe5a4b8ba5aa0df0,0x4b855d43df5675df,0x5a75df535500584b,0xe50e050058aa8553,0xc5c0550e0465df00,0x3f6df5c055f5c05,0xdf5c005c009d1e5c,0xdf00a07df5c5ca07,0xc55f3c55f05c0477,0xfdb55f3c3c55fdb3,0xc3c55f55f3c55f55,0xb3c55fdb3bdb55f3,0xdb3c55f0055f55f3,0x15dfdba44df265df,0x903df075df325dfc,0xfb25df2f4df113df,0x2dfdb975dfdbc25d,0x35df7f4df6f4dfcd,0xf175dfdbef4df000,0x584df084dfdb385d,0xdb6ddb3db5db3db,0xe0365df0e0ca4df0,0xb1e05d65df3f3df1,0xb989f2d96c89f95d,0xb9075df90e7b97b7,0xdf907b975df7b094,0xb962f9087df99e45,0xf6c89f89f4b7b7b4,0xb4bec6c4b6c89f89,0xb4b89f7b3b7b89f4,0xb4b8b89f9989f8b3,0x25df425df4b7b4b7,0xf7b4f4df7b4bf4b7,0xf4b7b97b94f4df99,0x7b34b4b573df875d,0xb6a4df4b37bf75df,0x94b4bfa2f4b8b998,0x6f657b0907b598b9,0x445df6c6fc6f63bc,0x75df60d0d6115df6,0x606b45dfa6385df1,0x97dfc75df66d6065,0xf3bc6ff45dfb3f62,0xba3c6f66c6f33bc6,0xac6f63b6c6faa0c3,0xc6fc6f3bc6fc6f3b,0x3df875dfa36633b,0xf6f75df6f25dfaab,0xf135df8f4dfa7d2d,0xdf33ff4df33fd75d,0xf74f6784df633845,0x75dfa0e36363784d,0x560a065a4f3dfae,0xdf0e000f0e000f0e,0xe0500066df0e04f6,0xe0b07df0e0477df0,0xfdb3c9900f2e05c3,0x3c00fdb00f3c3c00,0xf2e000f03c00f,0x5df9c44df9db3b2e,0x5df2e09d03df9d1,0xb205df2e0435df00,0x2e0284dfdbc75dfd,0xf2e06d2e030da4df,0xf5e0114df2e0565d,0x7a7df5e053e0fa0d,0xfa0df6c7b7b6c9e0,0xa0dffa0df6cfa0df,0xcfa0df6cfa0df6cf,0xfa0df2e0fa0df06,0xd44df7be05df3b2e,0x7be03df7bf15df7b,0x545df053e0235df0,0x384df673dfd75df,0xdf2e0ac4df2e032e,0x14df2e0865df05f3,0x5e053e05c0df5e04,0x5c0e056e08a7df,0x5c0df33b93b5c0df,0xf3b5c0df35c0df66,0xf2e05c0df03b5c0d,0x5df36633b2e05c0d,0x635df2e09c8f902,0x3e0306363305df2e,0x965df06f3df3e05,0xe80df5e0d14df2e,0x80df6e072fae053e,0xdfe80dfd50df99e,0x80dfe80dfd50dfe8,0xd50dfe80dfd50dfe,0xe80df0d50dfe80df,0x5df3b2e0e80df2e0,0xdf125df9e44df9f0,0x9313df013df9525,0xdf0735df0105df2e,0x5df0405df2e0835,0x773dfe75df645df5,0x30ea4df2e0484df,0xdf00d4df2e0155df,0x2e053e0465df01d4,0x5c0550502055055c,0xb229b05050050503,0xdf3bd71df33b3b33,0x32d71df00523bd71,0x3df2b85df3154df2,0xdf3c85df32002251,0x11e5b20022003884,0xe8331e11e3038c1e,0x335b5b35f6df88c2,0x33e1311383e5b15b,0x2e3795df8c1e310e,0x86e313495df83355,0x5bc72df88c2e81e1,0xa7df3795df31e13e,0x1595df2e81e11e3c,0x35b3e35b35b0e31e,0x10e31e85b815b1e1,0x51e312e37e13e313,0x8e3133395df81e35,0x21641df525521e18,0x5525521251325312,0x641df133b5b31221,0x641df51641df5b5b,0xdf32122e131231e5,0x1ae4df5355313695,0x53831e11e85b8515,0x875f1e81e13382e3,0x5b3e35b35b0e31e1,0x310e33e5b15b1e13,0xf01e312e37e13e31,0x5df495df33031a5d,0x85c01e15e313339,0x5c058010803c0df8,0x5c00a7df0010803,0x3b5b3c0df31ab5b1,0x5b5b3c0df133c0df,0x3c0df3c0df13c0df,0x1f95df35b3c0df00,0xa5df3e95df002e13,0xdf001fa4df003130,0xb41b1e41d41b47f3,0x1b73e1b11b1e11e1,0xdf0e42b5df3e41e7,0xdf5b5df1e41447a5,0xba5dfaa5df1e49b5,0x5df71e41c0df71e4,0x6e412e4fa5df44ca,0x973df1e11e48a5df,0x4df2e7ebada5dfa1,0xf2e74e1ea5df11ce,0xb2a5df41b1b4d72d,0xdf15b1b11b634df1,0xf4f85f1b4a5df3a5,0x1c0df775a5dfbb1b,0x146a5df43b5df41b,0x749a5df46b5df414,0x3df4b5df0b5df174,0x5df1b5df1b73dfa7,0x71c0df0b4df14f7b,0xde4df1c0df71c0df,0x81718f3df18b5df1,0xc0df71c0df71c0df,0x335b0e31b0e3faf1,0x39a7df01e312e31,0x5c01e35533035233,0x5b1e21e11e3121e1,0xce3be13e31e85b82,0x50e31b2e33e25e18,0x1e1421e400fe3433,0x34331e71b721b1e2,0xb21b4e25e19e47ce,0x14494f42a47df421,0xdf722773e212121e,0xa5df41b6b41b4476,0x34471b1b21b12446,0x244fb5df2441434a,0x24bb5df7447b7442,0x127a77a120e410e4,0x3fb7df136b35b322,0x2321e312e3677df1,0x1216e6df7b338833,0x4140e6b26b116b1b,0x7121213e31131331,0xb0e322127b2e37b1,0xe357b332336b0e36,0xe36e6df0e31f6df3,0x3e6b1e26b2230300,0xe26b1e2a6b6ba1e3,0x337b2e35e2322e32,0x31e25e33e2a7b7ba,0x2311315e3236b36b,0xf7b33811df7b3323,0xb6b1ba6ba26b1f6d,0x24242231330e6b21,0x27b77a3e2337b6e3,0x132b0e3633b35b32,0xd8330b3397df3113,0x1ba3b3b2f6df6330,0x242431331e3b1b3b,0x33c91df0e31311e3,0x2dfc91df977a2a92,0x7df0e3233b33b3f7,0xdf9320037e6df357,0x3b23b00335530ce6,0x3b3b1b3b1b3b3b23,0xe3a84df324243233,0x4df1912990e32320,0x9977b79960e233e1,0xb20e1229b25b261f,0x228e6df1220b7df2,0x20030023235220e0,0x9b002255200f6df9,0x1218b91b91b9b922,0x2cb5df941e2354df,0xb92d4df393290e24,0xf90e2110e2121998,0x3525e36b3397790b,0x1e26b2be3fb7df2e,0xe6b626b1e2a6b6ba,0x600fe27bce323361,0xb0e31b0e33e26a7b,0x77df3e340e323033,0x303230300e310e37,0xb3342245c01e3553,0x3b0e5213b1b10e31,0x1414341e31e53b52,0x22e312e324242424,0x25525151215154e3,0x4a4f47df4a1e1b55,0x2140f1a1e13e494f,0x76df7a2e72a686df,0x47a5df41b3b41b42,0x4a330e471e1b11b4,0x4cc5df9c5df4411e,0xdf7446c5df5c5df4,0x1e4a47c5df7449f0,0x771a0e13c5df0e41,0xe3182df718c5df7a,0x41e321e33b0e31b0,0xe310e30d3e30c6df,0x1e3553303230300,0x11e343b1b1b3b45c,0xb1b3b3b13b5b1b3b,0x31b3b773b3b1b3b3,0x4ac5df414143342e,0x8e312e374744c5df,0xf3df1bc5df19f0df,0x9f0df79f0df81719,0x6df0e211bf9f0df7,0x2121212121220121,0x21201220102212c,0x10e27d5df226b2e2,0xe20e121229d5df22,0x6b1e216b6b11e6b3,0x7b1e210b0b13e6b2,0x211d5df21fe4df2e,0x5b15b13e27b17b12,0x2e1a330e1837dfa1,0x1ba81812121766df,0x485b5b25ba211b5b,0x1e20e140e1411212,0x12212d5df8a78788,0x2e122a0e8221124e,0x66df2e141454141b,0x1e1b427e44e12117,0x3fe41e71b721b1e2,0xf2e71e21e425e420,0x110e48e13e20f4d,0x4ab0e1400e101101,0xab1e21e11bab1bab,0xd5df141b4b77ab92,0x411421e141141148,0xf4df974b791e23e1,0x15b15b14b4e25e11,0x61812120e13a1a5e,0xb5b21b5b1ba5ba21,0x25e1422141122185,0x1e240e1a0e8221e1,0x63115b15b1228778,0x97df1fd6dfa0e131,0x5b1ba5b161810b14,0x22b142e1a80e5b1b,0x1a80e1a0e10b1e14,0x82df887782a9281a,0xb7df623229b23b23,0x2241f2966df3226,0x920010021215220e,0x9b9229b02503e6df,0xe2454df28b91b91b,0x2e24219422813df0,0xdf19120e98b90e2a,0x997870e90e2a2f14,0x37df0e15b15b152f,0xe1c0f11866df17,0x101504e6df912001,0x285b1b5b1b5b5b22,0x2140e141d5df25e1,0xe1983d4dfa9a292,0x78482df80e211212,0x22122312216b2187,0x21eb7df0e2122313,0x6b6ba2121212194f,0x1e216b6b11e26b2a,0x1e21aa1e13e6b26b,0x17b3f4df7ba0e7ba,0x21217e211d3df2e2,0x5e15be13e27b17b1,0x5b1e2125e1a5b5ba,0xe20e123e11e85b82,0x1e12de14f4df2e81,0x1045b0e11b0e13e2,0x30e1937df131441e,0x15101210100e10e4,0xe11b5b1ba411400e,0x141e55b525b0e521,0x1414141414414414,0xe15f4df2e525522e,0xca5ba5525521e122,0xe132b131632b2b0,0xc68860ba597dfa4,0x2b661e0ca0c6ba0c,0xb8d2df2b122b212b,0x2a921ea0e1a1a0b0,0x2582dfeb1df9a7ba,0xdf231e26b0e21b0e,0x2677df21130e1837,0x25200e20200e2413,0xa6b6ba10e26b100e,0x3e6b26b1e216b6b1,0xdf12112554df1221,0xa121212212211913,0x4df7ba7b7ba1e21a,0xb4e27b17b121218f,0xdf342a37df421b21,0x1e1b56df12132556,0xb4156df722772244,0x71b1b21b1b2441b1,0x55402004141420e4,0x2410e4242e5df044,0xb0e2119f4df720e4,0xdf242877df421b21,0x1e1d86df121a2c76,0xb4076df722772244,0x22449a5df41b6b41,0x5df0e471b1b21b14,0x5df044144c5df40f,0x5df044554022404f,0x20e421441424240e,0x4df7c73df12420e4,0x2c0e2113e5df21af,0xdf2ceb5b0df6b21b,0x2c2c2b96df2c24a6,0x28a6df5a6df2c0b1,0xc7b22c720e42c12c,0x8a5df1b5b0df1b42,0x11b5b0df1b5b0df4,0x215b0df0b1b5b0df,0xdfbb25b0df9b1b2c,0x45e5df41b2c775b0,0x6e5dfeb42213c5df,0x2c7042c2046f5df0,0xdf11e5df0fd5df74,0x2c21d73df0b0b4e5,0xbf4df2c72c72c22c,0x2c22c12c7e5df0b1,0xab2c8b22c720b171,0xf18c33118cab5b5b,0xbf6df0e31212637d,0xb3e1307df18c138c,0x1bd6df4b8c0e84b4,0x4b1eab1abab1ab1b,0x8c0e14e5df0e1414,0xf5df01e10b14b0e1,0x95df011551022105,0x4df4b4b0e1ce5dfe,0x5b5b0b8c4b114bcf,0x60b34e0df0bc41df,0xb1266df30b67b7df,0x6df10b2b1b7df2b0,0xb2e97df2b0b2a2ea,0x80b6115c6dfa0b22,0xc41dfcd6df60b80d,0x1dfc41df0b1b0b1b,0x9e5df0b40b0bfbc4,0xfbfb0b10b120b242,0x4dffb0e10b1ce5df,0xb055020021e0bff,0x20e07e0df525520b,0x5125511552b37df5,0x50255000e1fa6df1,0xb7e0df1221dd6df0,0xdf10b0b1ab7e0dfa,0xb7e0df007e0df7e0,0x1212100e57e0df0a,0x15bf117e5df3e5df,0xe5dfae5df411d5df,0x1200ed5df2400b,0x4df00ee5df10b0b1,0xe2105df00e504d,0x253009b23b22e015,0x1e0aa6df2b77df23,0xb0229b1e05020402,0x29f5df628b06b009,0x8b0020e025e0200,0x24df00cf5df20e,0x21b0e2a3f0e07b6e,0x230e252320e06b0e,0x1e02210e2c77df21,0x25c0202255220042,0x26b00225e6b1e26b,0x22654df1e201e6b0,0x220021e02e2af5df,0x73dfdf5dfbf5df00,0xe7b002002b84dfe,0x20ef5df020305df0,0x5b220020e07b7b02,0x66df2e37df2009b2,0xe0502c0f12255211,0xb029b229b1e04012,0xdf2ff5df8b06b009,0x2506df306df22754,0xd5df022e02d8f2b2,0x6df28e0706df01e,0x20e0108b5d4df008,0x1b0e21e0682df4e0,0xf37df2320e06b0e2,0x24212255221130e2,0xb100225200411e02,0x216b6b12e6b11e26,0x6df101e6b026b002,0xdf2122854df12200,0x16bf2121606df406,0x7b12200221e0212,0x21f73df906df10,0x2001405df00e7b02,0x20020e017b0]) Qo To Tq rfl (by decide+kernel)
def R5:=[OC,KL,Fp::Io,Aj::JB,Aj::A::I::KR,Aj::IF,Av::Jp,K7,BK::Iq,Fs::Ks,Ca::Lr,NK,A::Hm::IC,A::At::E::IB,A::At::Od,[A,At,E,C,F,D,Di,G],A::At::E::IL,A::At::K3,A::At::Oe,A::At::E::Y::IZ,A::At::IB,A::Hp::IC,A::Ey::IC,A::Bm::IC,A::CI::IC,A::I::Bh::Ip,A::I::Ka,A::I::KP,A::I::Lu,A::I::E::IB,A::I::Od,A::I::KM,A::I::E::IL,A::I::K3,A::I::Oe,A::I::E::I2,[A,I,E,C,AY,D,G],M8,Qe,A::I::Kt,A::Ht::IC,A::BA::IC,OA,A::Ah::IC,Jq,A::Bd::Od,A::Bd::IC,A::Bh::Od,A::Bh::Mp,A::EC::IC,A::Cr::IC,A::Bq::K3,A::Bq::IC,A::Aw::Oe,A::Aw::IC,A::Aw::ID,Kr,Qi,A::E::Hz::Ip,N8,A::E::MA,A::E::Qa,A::E::B4::Ip,A::E::FH::Ip,MD,P8,A::E::U::IB,A::E::U::JW,A::E::U::IL,[A,E,U,C,F,D,AI,G],A::E::U::Iy,A::E::U::ID,[A,E,U,C,F,AI,G],M9,A::E::U::IY,A::E::EG::Ip,A::E::EH::Ip,Li,A::E::HL::Ip,A::E::AX::JW,A::Lk,A::E::Dx::Ip,A::E::HM::Ip,A::E::FJ::IL,A::E::FJ::Ip,A::E::AG::ID,Lh,A::E::C::D2::IZ,OR,Oa,M0,IV,A::E::C::Mz,A::E::C::Ce::IZ,OS,A::E::N7,[A,E,C,AE,Y,F,D,G],A::E::Mq,A::E::C::AE::IZ,Jx,A::E::C::HW::IZ,A::E::Mn,A::E::C::DB::IZ,A::E::OD,A::E::C::Y::IY,A::E::C::Y::JA,A::E::Qk,A::E::C::AQ::IY,OQ,A::E::C::De::IZ,A::E::C::H0::IZ,[A,E,C,Df,F,D,Al,G],A::E::C::Df::IZ,A::E::C::AH::JA,A::E::C::AH::IZ,[A,E,C,F,H3,D,G],Kz,N9,OK,A::Mm,Ld,LC,A::E::KN,[A,E,C,F,DD,D,G],[A,E,C,F,H8,D,G],[A,E,C,F,H9,D,G],[A,E,C,F,AY,S,D,G],[A,E,C,F,AY,D,N,G],[A,E,C,F,AY,D,K,G],[A,E,C,F,Ia,S,D,G],[A,E,C,F,AZ,D,G],ON,[A,E,C,F,S,DE,D,G],[A,E,C,F,S,D,Al,G],[A,E,C,F,S,D,N,G],[A,E,C,F,S,D,K,G],[A,E,C,F,S,D,C1,G],A::E::OE,OT,A::JH,Qd,LG,IU,Jw,OO,OL,[A,E,C,F,D,Di,G],A::KM,[A,E,C,F,D,AI,G],A::E::MB,[A,E,C,F,D,0xffffffccffffffcc,G],A::Ky,JI,OM,Jy,P9,Kb,Ju]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Um:LevelN true Ql 8 R5:=levelStep_fast (nl:=1511) (nx:=Tr) (decHints Qr 12819 [0x6df2d06df29b29b2,0x306df2316df2b210,0xdf2e0ed5df0506df,0xb37f1e02d6df0706,0x9b2b2b37f9b37f9,0xe06b2e037f2e037f,0x4df2b2ba06df0dc1,0xc06df01b4df2e0c8,0xf1e0dc006d4df2e0,0x882dfde023e0f06d,0x2e06df26b26b25e0,0x416df016df2206df,0x2002606df406df2,0x7f6b37f6b37f027b,0x7f0037f26b37f6b3,0xdf037f7b6b37f023,0x4df083df116dfb06,0x7ba71df7b02002d8,0x7b7b02002505df0,0xc0782df00a71df0e,0x55c0550402055055,0xdf42240505001050,0xb1b11be71df1be71,0x24242e71df00521a,0xdfa16df120041414,0x21b2200120021183,0xdf242c421e40421b,0x441e1c0f121a2d76,0x41b4c66df7227722,0x1b1244aa5df41b9b,0x26df0e471b21b1b2,0x6df21e4145c5df48,0x2226df744552e4b2,0x2283df12c25e4144,0x211705df72a526df,0xf72277221e1626df,0xf41b1b21b1b2982d,0x42c1e4ba7df4b26d,0x1626df11a2426df2,0xb0e4326df727720e,0xba5df41b45e0df41,0x11b1e11e1b41b3e4,0xe4926df3e41e71b7,0xe4551e41446c5df0,0xe4726df44126df71,0xe71383df1e15e412,0xdf525521e1605df2,0x12551525242245e0,0x5e0df42245525525,0xb5e0df11b5e0df1b,0x55e0df515e0df5b1,0xf12424141424241e,0x5df2e51483dfa26d,0x54741e71b7515180,0x71e17934df1e71e4,0xa0df41b0e47d3f1e,0x41b3e4ca5df41b4b,0xe43e1b11b1e11e1b,0x447c5df0e4536df3,0xdf4404836df01e41,0x4236df44126df226,0xdf1e1fd5df6e412e,0xf11eba036dfa1583,0xdf7075c00e1136d,0x5c0047df704070ba,0x5c01a7df0010707,0xdf1bba0df41b1b4,0xdf5b1bba0df11bba,0xba0dfba0df1ba0,0xdf4636df41bba0df,0xf00336df41414bb5,0xf736df11e5df0e5d,0xb4df00436df1683d,0xe11b0e1af3df0012,0x10d133441e1445b0,0x5101210100e12e31,0x1b5b345b0e1400e1,0x5b1b5b5b1e135b5b,0x6df1388775b81b5b,0x41414144144314e3,0x3d36df3133133141,0x1a05df838733b4df,0x1b2a82df8787886e,0x31e11e31e40321b2,0x1b3f46df72277223,0x4371b1b21b32431b,0x3552e320e31310e3,0x1e3440e34146df73,0x31e71b706f70e211,0xf1e71e13e31e4537,0x1e4331b31b0e37f0,0x3e1b1e131b1e341b,0x300e310e313e3433,0x35e42e343146df30,0xdf0df7075c01e15e,0x107035c05704070,0x41b1b405c02a7df0,0x3df0df3b1bdf0df3,0xdf0dfdf0df1ab1b1,0x4646df31bdf0df00,0xdf32e5df00414143,0x14b4df00313746,0x1b31d31b0e3bf3df,0xe341b1e433ab5df3,0xb73e1b11b1e131b1,0xf01e312e34331e71,0x553303523303aa7d,0x1be39e43e35c01e3,0x31b1b3c82df2e75e,0x1b221b31b1b34224,0x36df20e34371b1b2,0x337b733232313139,0x14142e3434646df7,0x2313134324242424,0xe1015df733773323,0x27271e212d3df121,0xba3b33b133b5b30e,0x310e3131e3b1b3b1,0xb3697df3f36dfa31,0x31746df6330d8330,0x56df1310e314140e,0x2a956df21e34b33c,0xb1b3d82df4b4b77a,0xe34375e1b31b431,0xc7302232001e3131,0x15e33e40e340033d,0xe7092df7eb77333e,0xb2441b1b4f0f7eb2,0x471b1b221b1b21b1,0x6df242004141420e,0x4144240044554024,0xe05df7eb3232421e,0x3b3b3272722443e1,0x1b3b1b1e3b33b3b3,0xf3d77df0e3633b3b,0x355302232003d36d,0xc56df24240e32003,0xfa56df90e32321e3,0x124df1956df1cf3d,0x1f6e82df891df633,0xf21f71f0e7891df2,0xb1b3eab11ab5b180,0xe03e120e14bab1ba,0xdf10030013135210,0x115510546df446,0xf1414143e1e56df1,0xdfa56df006dfff5d,0xb7d4df3956df35b4,0x4b112120e1f05df4,0x4b192df4bf82df4b,0x1b2421e434434b77,0x71b721b1e21e11e2,0x34343a36df22e41e,0xe40e374430e43434,0x33e25e15e2121e19,0xb223b6b33b4e36b3,0x3b1b3b213b1b11b3,0xdf2e363b773b623b,0xe36df2e3c36dfb36,0xdf2d56df1be349e3,0x27261e214d3df3d3,0xdf72617121e56df1,0x2420e4292df62cb1,0xb1e21e11e1b423e4,0x42431e41e51b521,0x4043410e410e434,0x2e424400e4240424,0xe51e21e11e425e41,0xe354e25e1315df2,0x1e36b226b333b31b,0x23b0e52a3b6ba33b,0xe3430320e31e53b5,0x300e310e3e77df3,0x335c01e355330323,0x252e2d13df2a0e32,0x4e325e3266df3325,0xe45525521e525525,0x3e1b41b3e41b41b0,0x1e41e71b73e1b1e1,0x4143430e4d27df43,0x45404240400e410e,0x4415e4566df4400e,0x83df1e175e4666df,0xe7eb4af466dfeb17,0x92df2e75e1415df2,0x223b1333b31b0e33,0x215b5b133b1e313b,0xb883b3b23b3b5b3b,0x41e3eb7df21e35b3,0x30300e310e30d3e3,0x2335c01e35533032,0xe13df11766df12e3,0xf3312e3212121211,0x66df11e383e3966d,0xb24c1df828181218,0x1e1b41b7e4492df8,0x71b721e1b211b1e1,0x15e4042d6df1e41e,0x400e4047c6df00e4,0x4e96df44336df02e,0xdf1e13e42c3e413e,0x5df2e722c2c21983,0xc720e724e12c1151,0x2e10b5df15b2e172,0x5ba1e5ba15b2e15b,0x847df4e11e85b83e,0xfe1607dfcf6df4e1,0x14e5df5e1996df08,0x6df196df0e140f3e,0xb4dfa576dfa7e149,0x92df3e8815df3e86,0xa1b5dfa9b3ba3ba5,0xb9b29ba29b1b22eb,0x4b47df2a3342a8b9,0xdf0a0e23aa0e3242,0xdf0a0e5a00e20917,0x22424d96df224436,0xe86dfa21a1e2a22a,0x5df8b22771e21122,0x1b41e2aa0e20eab8,0x442b5df41b4c0df4,0xa4a5e471e1b12e1b,0x4057dfc47df44143,0xdf744926df826df4,0x2e4a4536df7442e0,0x5e5df0e412e494fa,0x1a1e17a771a0e144,0xa2e72a786df2140f,0x2df71e76df934df7,0x3b5df41b6b41b469,0xb21b11b221b42244,0xc5df2434634471b1,0x42244c57df24414f,0x22e4636df7447b74,0x2424242421441424,0x7b15df77b83df144,0x271e215d3df121e1,0x15b30f15b1221227,0xb1ba5b15b114b5df,0xe131631180e5b1b5,0xdf797df11e16dfa0,0xd811a26df0b11a97,0xb142e1a736df6110,0xa110b114147a6df2,0x1f86df40fa1a80e1,0x2df887782a886df2,0xb5df41b27f41b479,0xdf0e477e1b11b445,0x1e4149c5df4c47,0x4dc740224b26df24,0xeb5e4144f96df004,0x3df12ceb3e46e5df,0x86dfaeba986dfaf8,0x6df911e15df7eba7,0xe7441e1c0f93e129,0xf7eb2e7a92df7eb2,0x6b5df41b6b41b4d3,0xb1b221b1b21b1244,0xac5df4d47df0e471,0x26df242240e04414,0x2e4144200445540c,0xeb22a093df12c242,0x1e1396df21f15df7,0x41f272722441e122,0xfda5df41fbd41f3b,0x41f1b4e41f3b7b5d,0xb80dfe8f41f41f1b,0xf0e0986df0e23663,0x6df4b66df452526d,0x26dfd26df0040078,0xf0e5080df0f26dfe,0xa54df0a6df00036d,0xf42c2c2e8f6a6df2,0x5df9f5df2424e66d,0x2a2a193df576dfaf,0xdf9025df080df90e,0x1df3df9596df9b86,0x24df1886df1f76df,0xdfaa424df324df2,0x80df892df080df08,0xacc4f0e7080dfac0,0xb5df15bcd15b1e2f,0xb0e5b15b5b15b118,0xe47df0e185b1b5b1,0x15210e01e1bc5df1,0x11a6df0011551022,0x47e5df0b1e136f2e,0x1406df306df14141,0xb86df1293dff86df,0xd4dfa886dfa7b4df,0x1812122e1125df89,0x78b92df82bf88118,0xf41b427f41b0e487,0xe11e1b41b3e49b5d,0xe41e71b73e1b11b1,0x44cc5df0e4057df3,0xdf744045b26df441,0xdf44836df01e4611,0x46e5df6e412e42a6,0x86dfa1393df1e11e,0xdf11225df2e7ebaa,0x27e495f2e74e1296,0x21b1e2121e11e1b4,0x4c16df16e41e71b7,0xe2121e126e4100fe,0x24e1211425df2e71,0x1ea5df5b29f5b13e,0xf5b29f129f2229f1,0xf229f95b29f25b29,0x9f95b29f95b29f29,0x1a6f36f15bc0f882,0xdf9218c5df1e76df,0x10e252626df21296,0x6df21136df81c0f8,0x6df22c12b54df13a,0x66df12c3e5df2139,0x606df506df22122f,0x4df29596df922121,0xcf99876df776df8b,0x5df98c0f89ad4dfb,0xf92c0f8c0f20e152,0x9889d92dfc0fc92d,0xf1bd0fda0df6b1b4,0x6b1b0c1ba6b4fa5d,0xf11bda0df22da0df,0xf21da0dfab1bda0d,0xbb2da0df9b1bda0d,0x4a341b94f77da0df,0xd5dfec5dfdc5df3a,0x42a6dff96df42210,0x6df7494f74726df2,0x3dfaa996df10e423,0x794fa2a0a6df2159,0x194f625df94f794f,0x6d3df7a6df2c96df,0x19d3df8d3df7d3df,0xdf12727b2c0e22c2,0x12632df13a6df1a6,0x416f8b294f724b17,0x5b1e11b5b1ba41e1,0x25b5b1b5b215b2e1,0x6df4e141488775b8,0xf5e14114114114d1,0x82a6a6df20e17a6d,0x86e10e4725df8787,0x2df828721e12c2e1,0xe1b423e42420e4f9,0x1b521b1e211b1e11,0xe430e42431e41e5,0x452440401e414041,0xe412e424400e4240,0xdf2e51e21e11e427,0xe154e24e1211825,0xe1a5b5ba3e15b11b,0x525b0e52115b15b0,0x1314100e1411e55b,0x1141e130e1157df,0xe100e15101521101,0x11693df1ea6df05f,0x51e1925df2e52552,0xe150e121e1fa6df,0x22115b5b15525525,0x25b351df5b351df1,0x5351df52351df0e5,0x2c5df1da6df2e11e,0x215151521fa6df51,0xe525522121212121,0xb0e4552552a25df2,0xb3441b41b2e41b41,0xb73e1b11b1e131b1,0xe43344242e31e71,0x404240400e410e41,0x3447b6df43300e45,0xb6df0e410e410e43,0xe470e48e5df0e4d,0x73eb35b6df313137,0xdf2e75e1d25df737,0x133b1b341b1b40a2,0xf19e0dfab1b9e0df,0x9e0df1b9e0df9e0d,0x779e0dfbb1b9e0df,0x4347b6df31b9a0df,0x4f16df4cb6df4141,0xb6df313ab6df3747,0xf39a0df739b4df3e,0x1fb6df1e25df9a0d,0x79a0df4b171ef3df,0x1a2df9a0df79a0df,0x1bab1baab11ab5b1,0x13113163114b0eab,0xd8110b1897df12a1,0xf2b1e16b16df6110,0xe1a110b114144c6d,0x2c6dfa993dfa1aa0,0x42a2df4b4b77aeba,0xe1b41b3e41b41b0e,0xe41e71b73e1b1e11,0x10e430e4f47df431,0x4404240400e41434,0x43c6df445c01e455,0xe11e49e5df5e412e,0xeba1c6dfa1993df1,0xdf2e75e1f25df2e7,0xb0b1bab1ab5b13a2,0x13163114babab0b1,0x414f97df2b14141e,0x10d8110b1dd5dfa1,0xb14141411a16df61,0xe10b114b0e10b120,0x20020b1135df4b0,0xe41b1e44b0e0b055,0x2001b21e11e1b422,0xe413e41e00e51b02,0x14e400e40916df22,0x21e100440022e4,0x1001235df00e502,0xb41b0e420e050011,0x1b21e11e1b3e41,0xf4341e00e71b021b,0x10e410e430e4557d,0x400445400241e044,0xe100440041e0416e,0x1335df00e7020021,0xa2df0070e0110100,0xe41b1e41b41b0e44,0xb001b21e131b1b30,0x424331e00e71b021,0x1e04410e410e4334,0x3344330044540024,0x300440041e0412e4,0x35df037702003131,0xdf0070e011010015,0x1df3b93b841df5a2,0x841df0841df984,0xb66df325300dc01b,0x902021e09fd2df9,0x25e09e66df661e05,0xdc0020e0bc6df00,0x624df001ff3df0e,0xb41b0e4f2f0e076e,0xb21e11e1b41b3e41,0x41e00e71b021b001,0x410e410e430e4543,0x4044554400241e04,0x415e4cc6df445c0,0x20021e100440041e,0x101001635df00e70,0xb176a2df00707001,0x1b00ab0ab1991195,0xe1c0f119191004b0,0x50102015012e0120,0xe1f66df1191911e0,0xe5df012e01123df0,0xdf2e0706df013e0a,0xbbd4df00dc6dfab4,0x8a2df4e010e0104,0x41b2e41b41b0e41e,0x1b21e11e1b441b,0xf4341e00e71b021b,0x10e410e430e4757d,0x24400ba7df04044,0xf0e45c0404455440,0x10e4cb5df0e40d6d,0xf2c440e0404410e4,0x21e100447400be5d,0x1735df00e70200,0x7a2df00707001101,0xb0dfab1b0df19917,0x1b0df012b2b1ab1,0xc1e01b2e01b0df2e,0x2c11f66df191910d,0x706df0ae5df2e01,0xb2b10e0dc00216df,0xec6df0bb4df2e012,0x11e0dc00cd4df2e0,0x5e0aa2dfde02c3e0,0xdf1b1b0df41b1b4,0xb0df2c1ab1b11b1b,0x1b0df01b1b0df001,0xf4fc6df401b0df77,0x3d6df0414140c5d,0x4af0df70be5df2c,0xa93df1d6df1816df,0x7af0df702c002c1,0xf001702c001835df,0xa2df00af0df0af0d,0xe26b26b2e2af0df9,0x221e6b36b6b31b2,0x22331e01e6b026b0,0x21e02e2696df233,0x1223340e23300220,0x3dfa43df1e2ba6df,0xe200221e04212b4,0x3e84df39d6df3005,0x935df037b7b00200,0x20e07b7b020020,0xb6b5b6b112124e12,0x886b026b00221e15,0x110011e0ae11e06b,0xe150e130e1213100,0x12100211e040e141,0x87b8020021e1001,0xe0110110101a35df,0xe55c06b226b20020,0x6b821df6b821df00,0x526b821df6b821df,0x56df05202821df00,0xdf2076df2c54df21,0x55c055020022223,0xdfbd6df050500505,0x2f84dfb93dfcd6,0xe26b1520dd6df022,0xb6b31b2e26b26b11,0x6b26b1e216b6b136,0x133a64df1222e33e,0xf2121896df796df2,0xb10e210e2121743d,0x33412233227b1227,0x5e3df0e3df1e2421,0x50e200e20200e211,0xb32323132e6df302,0x12121b35df7b37b7,0x210e26b13e27b17b,0x6b6b11e6b1b2e26b,0xe21e56b526b1e21,0xdf12112b64df1221,0x3221212212211843,0xf2024132f64df0e2,0x2110100e211914d,0x93df5e6df10250e2,0x121c35df2e51e21d,0x1e15b1e13e251512,0x1e135b5b3115b11b,0x11e85b821e5b215b,0x11fb7df131140e14,0xe12e3110d133be13,0x3300e15101210100,0xe83237e6df31331,0x18e6df118f35df83,0x21e1ba2df828824e,0x5b6b5b6b112121e1,0xb886b6b26b1e21e1,0x125e128e122e15b6,0xe13142e130e1213,0x1e100e1210121010,0x5df7b87b87b7b1e2,0xb2e26b4e25e17b14,0x26b1e25e6b1b2e26,0xe2c64df4e21e56b5,0x4df20239e2943df2,0x12f43df0e21232ec,0x250e202320200e2,0xfe93dfee6dfde6df,0x2345df2e51e2094d,0xb3e21e50e2fe6df2,0x21df5c6b5c06b226,0xf6b721df33b6b307,0xdf00721df26b721d,0xd54df2305c202721,0x22323df2476df3,0x5c05c035c055c02,0x2f6df305c03a7df0,0x3b20022003194df3,0x3b5b3b3b333b1b31,0x12e3410e32e3b15b,0xf0e311996df110e3,0xdf93313474df374d,0xf6337b7332233d57,0xf33807df1313f95d,0xe1745df4b1e3707d,0xf8c1bd3df1ad3df1,0xb884b8ce22df007d,0xb5b335b5b326f4b4,0x5ba5b5ba15b5b135,0xe35e13113311380e,0x997df33e85dfa310,0x33695df0b33c97df,0x111e30a5df6330d8,0x388330b3907df313,0x1507df133845df83,0xa107dfa6181104df,0x1ab1b1da2df2e88c,0xb5bab5b1eab1abab,0xf18c18c3e14144ba,0x3132210e01e17a0d,0x10a95dfeb1003001,0xf30e1407df001155,0xdf4b4bbc4df3007d,0x4df514df5e14b545,0xb884bea2df4b1161,0x87e5b15b335b5b34,0x1e310e37e13113,0xc83028c3795df8c3,0x335e18ae3130033d,0xe82b2df8fa2df2e8,0xb333b3b375f8c3f2,0xf233b3b5b3b5b3e3,0x576df3707df3274d,0x3bf5df1007df1f8f,0x95df35230e03360e,0xf300335530995df8,0xf0e38c38c2e3907d,0xf1004df207df991d,0x1df633824df1107d,0x991df90f60b2df99,0xb5b181f90fd4f0e8,0xfbe185e5b15b5b15,0x1e12b1b06dfa06d,0xc95dfb95df15210e,0xe1507df00115510,0x107df3cb4df207df,0xe18645df88ed4df3,0xb2df880e188c18c0,0xe31e11e83b2df81,0x5b1e135b3e35b35b,0x310e31e85b83e5b1,0x5df3312e3be13e31,0x1e3511df83303579,0x5e18ce31331a5df0,0xb5e313b5b157f2e8,0x5b3b3ba3b663ba33,0xe363b883b65b3b3b,0x1a116110e3807df3,0x36181ce5df1407df,0x1be3095dff85df2e,0xf83e6a6ab91df8e3,0x131e14b2df68b91d,0xb2b2b5ba15b1e131,0x31131e85b83e5ba5,0x3295df195df05fe1,0xe10e311311311311,0x82b82b882ba2ba86,0x1b0e33b223b88f3e,0x2a1e3ba33b3e33b3,0x20e31e53b523b0e5,0x523df2a0e321e343,0x3767df3e325252e2,0x30352330301e3130,0xd07df335c01e3553,0x1e5255254e3527e3,0x115b11b4e1552552,0xe5215b1e1a5b5ba,0x140e1411e55b525b,0x13101127df1303fe,0x510152110101131e,0x520e1e07df1100e1,0x1124e1c45df2e525,0x41b1b45525520e15,0xb133b3e33b31b0e3,0x3b1b3b3b13b3b1b3,0xe31b3b773b3b1b3b,0xdf41414343e34320,0x3e37474de5df4417,0x30300e310e3677df,0xf335c01e35533032,0xf7e3717df2e3617d,0x1517df1d45df441d,0x7441df4b171204df,0x6b2df441df7441df,0x3b3e33b31b0e31e1,0x3b23b3b6b3b21e13,0x4310e36b3b7b6b3b,0xe313e3be10e311e3,0x553303230300e310,0xe14bbe31335c01e3,0xb37b2df4b24b7b25,0xe3b0ba0b0ba33b5,0xe320b2a31457df3,0x833632a4dfa3132b,0xa3a0e3c85df6330d,0xb055020023e30b3,0x2e33b1e33b223b0b,0x3b3b003b3ba3b3ba,0x23df2a5e300e53b0,0x1e0520200bc6df28,0xf985df2e3987df33,0x23e30300e300a85d,0x924df00a0300e300,0xb5b103f0050e0550,0x5b13e33b31b0e313,0x3b05b3b003b0b15b,0xf13e34320e303b88,0xb0011923df11676d,0x10e30d0e31e01800,0x33553300231e033,0xe3031e0312e35c03,0xdf0e01800b001300,0xe342248b2df003c1,0x213b1b13e33b31b0,0xe303b773b023b002,0x41414343e34320,0x3a87df0e31e04202,0x553300231e03310e,0x31e02e35c03033,0x2001055df0300e3,0xb6b1b6b20020e017,0x6b06b006b026b6b1,0xdf10e020e01e2424,0xc4df0eb1e01ebb87,0x2007beb9e0507b0e,0xe36b226b5e0eb00a,0xb6ba33b3e33b31b0,0xb6b3b023b003b2a3,0xe321e34320e303b7,0xe07b2020022eb2a0,0x3310e3c87df0e31,0xc03033553300231e,0x2300e3031e02e35,0xfb1df0e0a7b020,0x1df5b101df9b2df,0x101df00e101df5b1,0x776df2121dc03b00,0xdc6dfee5df0b23df,0xdf0806df00ec6df0,0xb4df2e0125100c06,0xc03e4df0fd4df50d,0x4df1e02b2b1e050d,0xe0dc0fd4df3e0db,0xe0bb2df4e08c0e0a,0x3e33b31b0e31e3b1,0xb003b3ba3b3ba33b,0x34320e301e3b03b3,0x3dfb17df876dfa3e,0xb08c008cac23dfa2,0x3310e350e31e0dbd,0x30023300ca7df030,0x17df335c03033553,0xe300330e0301e3c,0xdb08c00a155df030,0xab2df000c1df0e0a,0x2e29b21b669b4224,0x29b00221ab1b11b,0x24424424408b779b,0x4202004141432442,0x21e021f93df611e0,0x5df0255df078b700,0x32113c3df0e21158,0x10050e200221e0,0x5b16200202001702,0x1b6321dfaa66a1ab,0xb15b5b11ba321df6,0x5b321df00321df0,0x1610321df88321df,0xb002e12a412641a,0x1e0a11a6111e0180,0x1355df06b71df606,0x261e03a113a0d61,0xb0227df010056560,0x71df0e0180304df0,0x21df9b229b98f00b,0xe55c09b521df9b5,0x29b521df9b521df0,0xf2256df2521df005,0xf2976df05202e54d,0x5c00e5020022d23d,0xf0a3df327df7f6df,0x50050502002294d,0xe0df520427df0205,0xdf8dae0df8d8b8ba,0xdf1e5ae0df58dae0,0xf1e58dae0df8dae0,0x54df8b356df5ae0d,0x3df8ba76df1e58bf,0xf8f6df55c2e58be2,0xe5394df1a3df527d,0x1b1b40e5627df00f,0x9f1b69f6669f69f4,0x11b1b69f61b669f6,0x69f1b69f69f1ab1b,0x4669f7769f61b69f,0xf442644db5df4464,0xdf141a96df43db5d,0x4fe5df4b27df46d5,0x7df69f6df10e4747,0xb3df3a3df2a3df3b,0xf7f4b7df6817df1e,0x711df7711df665af,0x85df711df455df67,0xfcd3df2639f6df16,0x115e3df0e3dfdd3d,0x260a22df062727df,0xf1c27df106575706,0x7711df766171404d,0x90df9b229bdb2df6,0xf9ba90df66a90dfa,0xdf61b6a90dfa90d,0xdf9ba90df1b9ba9,0xf52a90df0e529ba9,0x2622456df1e5a90d,0x6df2246224366df2,0xe25252e2033df2b7,0xa3df5b7df6af6df1,0x3e52255226fb3df4,0xdf063af6df5555df,0x5052216e24dfa24,0x25c00a4df4e50512,0x140e520e521e5255,0xe11b5b5b1b5ba41,0xb5b5b15b3e15b11b,0x1488775b81b5b5b1,0x1441441144113414,0x837df13114141414,0xdfa0e1537df1e131,0xdf87878eb4dfa437,0x1210100e10e4655,0xdf878785e100e151,0xf66de0dfa1221eb2,0xf61b6de0dfaade0d,0xdf215b5b11bade0d,0xdf62de0df9b5bde0,0x212216de0df88de0,0x12122e1224122312,0xb7df6211a62e1212,0x8c71df662822dfa6,0x13a0d611755df686,0x6565606220a06224,0xf82618121737df10,0xb226bfb2df62c71d,0xdf66990df990df6,0xb6990df990df6b99,0x990df1b6b990df61,0xdf0e526b990df6b,0x56df1e5990df5299,0x46023556df226225,0x3df2b96dfc76df22,0xe25251e27d5df213,0xa3df7b7df6bf6df1,0x3e522552260c3df5,0x7df61337df5855df,0x22167c3df6c3dfe9,0xd64df4e505420505,0x22e525b37df525c0,0x26b16b1b11255255,0xe10e6b216b6b15b2,0x11213134194f1420,0xe1436321e1c96df,0x955df7b7b16a3df6,0x7df21e10e3df217b,0xdf6117b7112211e5,0xe1ed3df12212e34,0x17b121212827b1e2,0x6b666b6b10e21226,0xe25b2e26b216b6b1,0x56df1161e6b626b1,0xe20e1c96df12211d,0x6a3df61212121211,0xdf667b67b61e21e1,0xe3df2ed3df27ba55,0x7b7b1221247df215,0x80e27b6e2c34df61,0xb0e1a5b5ba1e15e2,0xb2115b15b2e15b11,0xe142e11e85b821e5,0x31f47df13ee13140,0x7a3df1447df0e141,0x5df3e82a347df211,0x1101da7df04e18b5,0xe15c01e155110152,0xe180e120e1747df0,0x12210c2df8288280,0xb15bf11df5bf11df,0xdf9b5bf11df215b5,0xdf88f11dfcb2f11,0x212122e121215b2c,0xf217a3df147df121,0xdf2c0df208f547d,0xdf2c0df82c0df82c,0xdf647df12c0dfc55,0xc0df81b34df21947,0x22c0df82d34df812,0x5b30e12111c2df8b,0xb1e23e12120e136b,0x11335b6b886b6b26,0x1341332133de12e3,0xf7b37b87b3232313,0xe1847df0e17bd55d,0xe12101210102e141,0x6a41b1b43e25e100,0xdf61b64c0dfa1b6,0xc0df15b1b11b1b4c,0xdf4c0df1b4c0df4,0xc0df774c0df61b4c,0x3a442644a4464464,0xf5df4d47df41414,0xdf1cf6df10e47474,0x6a6a118a3dfa6607,0xdf672e0df72e0df6,0xf1147df12e0dff55,0x1138a3dfa0d6847d,0x2e0df706260a062a,0xdf15c0a34df65755,0xf766171504df1e47,0x6b2e22c2df672e0d,0x6b1b2e26b236b6b3,0x331e56b526b1e21e,0x25be2d96df22e322,0xf3457df342032233,0x5df535532323494d,0xe2128c3df0e21206,0xe20250e200e20200,0xef0df42243e21e51,0xdfef0df1b1b61b6,0x11b1bef0df61b6ef,0x52ef0df0e521ab1b,0x442442441e5ef0df,0xf141e96df4320422,0x10e4242424248d5d,0x5225522119a3df61,0xf97df6115165df3e,0x52211ac3df9c3df,0xc0834df4e5052205,0xe520e52515121515,0xdf5b66a41df3b3b0,0x41dfa41df1b66a41,0xf64aa0e313150f6a,0x7df1311262423c6d,0xb447df12e60e1380,0x47df6611e3df2b62,0xdf60b0e141422b2f,0x67762962332e6f22,0x3b229b9b63b2650f,0xe32328b61b669b92,0x42cc6df6420a6df0,0xe23236707df260e2,0x2547df347df21e60,0x50e23e3dffd3df2,0xe20040025522002,0x33b24df161290520,0x291f6677b70e60e2,0xb91b9b925b229b9b,0xdf1e21e56df18b91,0x6df941e23a6df1a6,0x9636329110e2420d,0xf2b22747df12998b,0xf925220e02214e3d,0x5200e2002002657d,0x2df90e2110e21210,0xa5b115b5b167763c,0x3635e180e5ba5b5b,0x3dfa0e1a80e1a0e1,0x4df6110d8112b15c,0x5502002110b1a143,0x1e1a5b5ba1e10b80,0x5b5b005b5b2e15b,0x6df100de100e55b,0xa4e1587df110110f,0x65df00e500e4df00,0x334df234df110e04,0x211534df0100e100,0x35b5b31e13e01100,0x5b15b3e15b11b0e1,0x300e85b05b5b005b,0x1004e140e141311,0x313311330d133011,0x5df0388009c00313,0x5100211e0111e066,0x80e011011e010011,0x5b1ba41144c2df00,0x15b3e15b11b0e11b,0x1408775b025b0022,0x1441441144114414,0x7df1310410210014,0x787020023e13168,0x211e0110e0765df,0x110011e010011510,0x6b116b1b120021e0,0xe14146b05b006b02,0xdf787df12c010e01,0xbeb00aaa3df114c3,0x10914df012015e07,0x1e15e013e015e050,0xe15b11b0e1a5b5ba,0x85b025b005b215b3,0x7e140e142e100e,0x1887df13101102c1,0x8020021ba3df3e13,0x10110e0865df00e,0x55110021100ba7df,0x110e01015c01011,0xdf5c2df0080e011,0xff0df3bff0df3bff,0xfdc05b00ff0df00e,0xf76df2c43df2b66d,0x353cf5df001233df,0x6e0dc008c0e0a662,0x4df0c24df50604df,0x604df5e050dc0e2,0x3f0e088e0c24df3e,0x11b0e1a5b5ba1e11,0x5b005b5b15b3e15b,0xe142e100e85b05b,0x1513101101006e14,0xc00a0e1267df1e13,0x11e0965df00e8008,0x21100ca7df0101,0xe01015c010115511,0x2df0081e01100110,0xe11bab1bab41146c,0xb0022112121e1ab1,0x44141404b77ab02a,0x104114411441441,0x11312132e1041011,0xa65df074b702002,0x1100110011e010e,0x2020e0112100211e,0xb0df3b2b0df4b200,0xb2b0dfa33b3b33b2,0xb2b0dfaa2b0df2b2,0xf0b1ba2b0df2b1b2,0xdf00b2b0df002b0d,0xdf302b0dffb3b2b0,0xaa2b2ba3064df857,0xb000b2a42b22b4,0x2b33a332b330fbfb,0xb0867df031a330d,0xf03241dffb0fb4df,0x2b02b1e0a0e0b65d,0xa52b0022b1e01a0a,0x7c2df00241df1e05,0x1df9b921df9b229b,0x921df9b921df9b92,0x1df005200e55c09b,0xf2164df2656df292,0x205202333df2086d,0x3df967dfdf6df200,0x25c00e50594dfca,0x505002002055020,0xb1e11bab1bab4114,0xbab0b11ab11b1e1a,0xb4b77ab4b1babab1,0x1441144114414141,0x14140e134110c6df,0x131e1ea7df0e1414,0xb18fa67df0b11312,0xe4c65df4b74b74b0,0xe15101210108e10,0x9b8c2df4b74b70b0,0x890df9b890df9b22,0x2b2b890df890df9b,0x90df890df9b890df,0x1b9b890df2b1b2b8,0x890df52890df0e52,0xf2264df2756df1e5,0x33df2b2c86df186d,0x6df1b6df40b6df2c,0xdfbd5df2242b222b,0xbef6df25251e2cd5,0x4df694df2bfa7df2,0xdf32b02b3ef6dfd9,0xf2e525523e4df1e4,0x223e522552e2f65d,0xe5202e505320505,0x8c0df3b8c0df0e52,0xf3b8c0df33b3b33b,0x8c0df0e5c03b8c0d,0xdf008c0df8c0df0,0x3364df957df33b8c,0xf433df277df286df,0x6c6df05c5c03d5d,0x4df3377df31f5df0,0x4df0035c0355c079,0xf00f57df05c5c00c,0x105c04a7df00704d,0xbce0df133b6b3122,0xbce0dfa1ce0df2b2,0xdf21bace0df2b1b2,0xf6c2ce0df9b6bce0,0x36bce0df7b6bce0d,0x2412241211211312,0x1332b33212121212,0x577df311330d2b33,0x811df3811df7b323,0xb7df2b10e3275df,0xb222b12b12732df1,0x2b5a52b0a220a02,0x9c2df8b2811df7b2,0xf16ba4f6ba4f1221,0x4f6b1a4f2b6b2ba4,0xb6ba4f2b1b2ba4fa,0x1e5a4f52a4f0e521,0xf5a6dfd86df12121,0xdf21e33df1218a6d,0x2241025a6df419d5,0x212121216df016df,0xb1b7df2b307df121,0x7dfe94df1cb3df2,0xa4df32be97df2b3f,0x5df2e525524a4df3,0xe51225155210e237,0x505410105220e510,0x1b3411455255202e,0xb0b11ab11b4e133b,0xb77ab4b1babab1ba,0x14414414434131b4,0x1331414141411441,0x7df311330d133133,0x75df4b34b730b3d7,0x10100e14b6e10e34,0xb74b70b00e151012,0x5b6b0e1211ac2df4,0xb1e2112124e15b6b,0x2be122e11e56b526,0x1e211312135e1211,0xe14102e1675df2e5,0xe200e1210121010a,0x4e11bab1bab41143,0xb52ab0e5211ab11b,0x1144114414141e5a,0x40e104112d6df144,0x7df133e141411411,0x5df2e525521131f9,0x10104e122e10e477,0xe520e5200e151012,0xb1b2b2bab12b2b10,0x140e143e14babab0,0x132b11312b0e122b,0xb12b0e1875df4b2e,0x2b133141422b1e12,0x920b2b22b12b12b1,0x923b229b0b0b2b77,0x6a6df28b91b91b9b,0xe2922632324241e2,0xb1292b80df998b90,0x100219120022b12,0xe90e29205200e20,0xb92122162f9977b7,0xe145e14b91b2b2ba,0xb17df29122122140,0x6f1194b2e4df2b2b,0x1200100e12120e1a,0x110120221004001e,0xc5ba2b779b1f90e2,0xf10e0c0ba0b0baa0,0x631ea20b2aa1e87d,0xbaa312b1aa66aa13,0x80d8a62b2b0aa2b2,0x187df0b2bbd2df6a,0x12210e0b55a222ba,0xfa15b5b15ba65b6a,0x1ba741df61b6741d,0x741df52741df0e52,0x12242e12112111e5,0x1a61121212121224,0xa75df3e52255222e,0x87df513a010d6115,0x2205052251515215,0x5525c0ad2df4e505,0xa33b3b33b229b552,0xb541dfa3ba2b3b2b,0xe521ba541df2b1b2,0x1e5541df52541df0,0xb2e86dfa3464df23,0xe242b224a2f33df2,0x2b33a332b3325253,0x523987df531a030d,0x5220e3b75df53553,0x5220505223e5225,0xbb41df55255202e5,0x46df2bb41df6b2b2,0xdf0b30f2b5b2b2b9,0x6df2b12b2bfb6b41,0xe12b162ba22b214c,0x24111e3df1e2b663,0xb2b0b2b62b620b2b,0xe0df60b2b62b62b0,0xe6e0df1b6e0df1b6,0xf6e0df5b6e0df5b0,0xe0b10b124244e0d,0x630e1db3df1407df,0xa0dfd75df4e0df63,0x804dfb97dfdb3df7,0x7dfeba20022b12b1,0x2dfeb2b00a002b48,0x2df4e0df1105509d,0x11dfa11df66886cc,0x5b660ea11df3b66a,0x21c6df6c56df50f6,0x907df3df5df16126,0x7df334e630b30e63,0x2b267df61904dfd9,0x60526f24df62b1,0x222b001002b5562,0xe60d2e650f633055,0x1df001df2bb3f0,0x1df001df0b5b2b2b,0xffb001df5b2b2b00,0xbb97df21212bf86d,0x6df12b1d6df2b10,0x2b1507df116df2b9,0x7df2b30bd97df0e1,0xffb4e4df2b632bc1,0xe2b10b12b2be75d,0x2b2002b0522b2bfb,0x550222b003002b55,0xb6dc2dffb0e0b110,0xbb6f2b2bb6f2b82,0xffb65b2b2bb6fb6f,0xd6df2b192b2b2c6d,0x616df2b516df12b5,0x4e4df2b62b60e2b6,0xf0b2bf24df1e2b66,0x2b020e2b002b187d,0x2b62b0e60b62ba06,0x12b2b16b666b1221,0xd21b2e2a46df26b2,0x12161e6b626b1e21,0x1211e20e17a6df12,0x1e21e12b2b121212,0xe3df2f75df667b66,0xb12b121215e3df20,0x250e200e20200e22,0xf1b051df42243e20,0x1df010b1b11b051d,0x1b2e0051df2e005,0x40141424240dc1e,0x10b0b11e022e042e,0xdc007c4df2e032e0,0x4df2e010a04df5e0,0xb93be41df03fe091,0xb0be41df33b3b33,0xe41df2e0e41df03b,0x4df930dc1e01b2e0,0xb0b096df386df356,0x22e042e09043df0,0x2e030894df30b31e,0x4df5e0dc0022e03,0x2fe0e24df2e010b,0xbf41df42245c2e05,0xf01ab1b11bf41df1,0xb2e0f41df2e0f41d,0x141424240dc1e01,0x7df11e022e042e04,0x1c4df2e010b3dff8,0xe0dc00ec4df2e030,0x14df2e010c04df5,0x195b19e02c1df8e0,0xb15b151df5b151df,0x1df2e0151df015b5,0x1910dc1e01b2e015,0xe0402f5df2e01e19,0x1b3df097df11e022,0xdf2e0302c4df2e01,0x12e012e0dc0e03e4,0xf5e0ec2dfce022e0,0x3b33b8e0df3b8e0d,0xb8e0df3b8e0df33b,0x58e0df008e0df53,0xa57df308e0df0e5c,0xf77df486df3664df,0xc050054d5df733df,0x994df3197df305c5,0x503c4df506a7df03,0xe05c5c050055c035,0xf59e00f5c0000f0,0xf0000f00f500f000,0xfb57df856df00f00,0x87df586dfeb5dfbb,0x7df055d5df833df0,0x8c6df3f5df507a,0xf297dfff6df7f5df,0x8a7df05a94df2b3d,0x170df05054c4df50,0x4df00067df50056d,0x33b6b31e25c5c021,0xe022e0206b9b6b9b,0x1e2322308b1e022,0x7df31e022e04022e,0xe032e030b94df339,0x2e01026e08b0e022,0x12215c2e0502fe02,0x2015b5b15b9b5b9b,0x2108b1e022e022e0,0x40023e012112121,0x7df11e0216df023e,0xe03022e013b3df49,0xe012e011e08b0022,0x2245e0fc2dfce022,0xdf01ab1b133b1b34,0x1b2e0e91df2e0e91,0x40141434230dc1e0,0x97df31e022e042e0,0xc0022e032e030136,0xdf2e010d04df5e0d,0x52e00d2dfce0314,0x27f1b27f42245c2e,0xb2e027f015b1b11b,0xdc1e01b2e027f01,0x7c6df04014142424,0x406f5df04f5df2e0,0xdf12e022e02d6df0,0x917df014b3df797,0xc4df2e0305c4df2e,0x4df2e011e0dc008,0x611df9e022e010e,0x5c2e052e01d2df2e,0x5b5b133b5b3195b1,0xdf05b2e0cf0df01,0x1930dc1e01b2e0cf,0x1143df11196df13,0x22e0405f5df2e01,0xf2e03013997df31e,0xdc0e022e0306c4d,0x2e010f04df2e012e,0xd2df2e0511df9e02,0x66b1e25c2e052e02,0xb2e06b2e0202e6b6,0xe022e05e206b1e01,0x2e067b3df6007df2,0x1026e07b1e0ec4df,0xf0034df2e0467df0,0xe6b122103fe0134d,0xf06b2e02012b2b11,0xb1e01d01b2e0e46d,0x22e0121121212106,0x12b2b11e0216df0,0x7b005e4df2e032e,0x9b6f04fe0914df5e,0xbb6fb6f66b6fb6f9,0xb6f2e0b6f0b6f2b2,0x956df0dc1e01b2e0,0x2e092b2b886df966,0x16df022e06d6df04,0xe062b2b107df1e07,0xdf5e0dc0e03e4df2,0x7f41b1b406fe0e24,0x7f15b1b11b27f1b2,0x727f01b27f0027f2,0xb5df4c57df4027f7,0x5df003d6df41414f,0x97df104706f5df4f,0xdf00a17df19b3dfa,0x85df07611df709c4,0xf0e0170e04df0010,0x1df122167f00611d,0xabab1abd41dfabd4,0xd41df2e0d41df01,0x1396df121210dc5e,0x17e0400501343df1,0xdf2e01ab3dfb97df,0x24e011e0dc3e0fc4,0xab5b1ce0ba7df5e0,0xdf15b5b133b5b31,0x5bcf0df00cf0dfcf,0xf30cf0df88cf0df0,0xbf11496df131d57d,0xf301808f5df00117,0x6c4df00313c97d,0x10185df03511df8,0x11df0e0180f04df0,0x6ed6f99d6fe4f005,0xdc5e0d6f2e0d6f0,0x86df9864df9a56df,0x98bfb33df9596dfb,0x207df7e0ef5df2e0,0xc94dfbb3dfd97df,0x4e012e0dc6e03005,0x72fae0ca7df5e05,0xa4f6ba4f6b226b3e,0xe526ba4f6ba4f6b,0xb56df1e5a4f52a4f,0xa6dfd86df2964df2,0x1e2416df2e33df28,0xdf2b7df017df2525,0xf2e525525a4dfdd2,0x525521e52552485d,0x1df33b6b36b226b5,0x21df26b021df6b02,0x1df6c2021df9b6b0,0x4df236b45f7b6b02,0xdf2896df796df3a6,0x7b27b2e27e3df6e3,0xdf3f94df3ab7df32,0xf45f345f7b323cb7,0x2832dfdb7df2785d,0x45f7b245f7b7b45f,0x3d2df8b2]) Qo To Tq rfl (by decide+kernel)
def RF:L LN:=(R4++R5)
theorem VF:LevelN true Ql 8 RF:=(LevelN_append Ul Um)
def VV:=toC16 RF
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VI:414=RF.length:=by decide+kernel
def RG:=[By::Iq,Am::Iq,AD::Iq,M::Io,P1,Ob,Ag::Iq,Oc,MC,NM,IK,LZ,NL,ME,Ks,JB,A::Bh::IC,Jk,A::KP,JV,A::E::C::AQ::IZ,Na,IA,Kd,Jc,JC]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem VG:LevelN true Ql 9 RG:=levelStep_fast (nl:=414) (nx:=VV) (decHints Qr 2790 [0xdf21d01d2fd0df0,0x33df242f0554fd,0xdf1ccf0b23df232f,0xf0743df111f0c43,0x245c050505c0a9f8,0x1bfd0df1bfd0df42,0xdf00fd0df21ab1b1,0xd0df55fd0df02fd0,0x80f054141424240a,0xe0fa3f10420552f2,0x1f05ad0df5020021,0xad0df0015020016,0xad0dfb0f00ad0df,0xdf3b1d01d3b3a0df,0x3f04bfb3f42f03a0,0x71f0553b03df62f9,0xf75fbcf0d43dfc3f,0xf05c044ff4f0643d,0xf5c85f0506d5170d,0x3a0df3b3a0df763d,0xf3b3a0df33b3b33b,0xdf003a0df53b3a0d,0x70df553a0df053a0,0x57f13f3f2f72f301,0xf30550500591fc4f,0xd4f5f4f05381f3e4,0x5003f03170df5005,0x170df0e0550500,0x1d01d5b0e0df0e2f,0x13df1ccf00e0df5b,0xf71f0a03df1d2f03,0xdf23f83f0133dfb5,0x5c054f97f0551a23,0xdf1ab5b15c05050,0x5b5b15b0e0df5b0e,0x50e0df000e0df51,0x5f100e0df550e0df,0x1167f1187f1a5f10,0x51f0f33f10150500,0x177f05111df50500,0xe01505a1f597f05,0x5fbf5c95f00111df,0xf55c55c55cfbf55c,0x55c55c5c9f5c333d,0x1ffbfd1ffbf6d6d5,0xfbfd1ffbfd1ffbfd,0xd1ffbf5d1ffbfd1f,0xa7ff3fe5f5fbffbf,0x5d5fe9f04f43f0af,0x12dfc7f5b0f812df,0x55e2f1af5b7ff9f7,0x4c5f595fb12df2af,0x40cf1b1d41d1b0cf,0x22df3af409fa22df,0xfc22dfd7f4433dfe,0x4f90df632df1623d,0x2df11f4363df6af5,0x1b45c754575c4503,0xcf11b0cf1b0cf41b,0xb0cf0cf10cfab1b0,0x770cfbb1b0cf0cf1,0x418f4f22df41bcbf,0xf5af1632df1a22df,0x922df4332df4822d,0xf132dfb22df17474,0x432dfd22df14af14,0xbf7cbf7cbff7fc4f,0x1732df532df108fc,0xf7cbf4b17124f67f,0xd3b96f3e9fcbf7cb,0x2df3af396f3b1d31,0x73df513df452df74,0x3df542df7af15f36,0xaf64f82f3503df40,0xff42df530d352dfa,0xd5c359afbcf3463d,0xcc42df9d536d59d9,0x3b96f3b96f153df5,0x6f3b96f96f33b3b3,0x6f3b96f96f3b96f9,0xd9d3b96f9d3b96f9,0x2df3a32df38f33b9,0x4af14fd42df28f24,0xe0f052df8af042df,0xaaf82f31e9d142df,0xfc32dfb32df352df,0xd3f5f3152df3d32d,0xa42dff32df9d39d9,0xe9d932dff0f252df,0xa0df5521d552f9f6,0x3df252613df2525,0x5f8f552533df5521,0xe526d1e5255254f5,0xa0df9b229be43df1,0xf5a0df9b5a0df9b5,0x5a0df5a0df9b5a0d,0xdf525a0df0e529b,0xf2ecf2d52df1e55a,0x162df0e224f2e52d,0xf062dffcf2525522,0x25262df5248f932d,0x2e5a1f1e5201f3e5,0xbb2f4c5f0e520e52,0x72df4b2f1b1d41d1,0x6fb72df572df66f1,0x1d7f4f43df1eaf47,0x4563df78f54633df,0x54575c45472df32f,0xeb2f41bb2f1b45c7,0xab1b11bb2fb2f1b0,0xbb2fb2f1bb2fb2f1,0xdf41bb2f77b2fbb1,0x2dfb72df572df172,0x2df4e62dfd62dfc6,0x872df4f62df14127,0x672df17474072df4,0x972df372df1a32df,0x60df7860df34ff2f,0x2df1b62df860df78,0x860df4b171ecf1a7,0x1a7f860df7860df7,0x11cf5b1d11d5b1cf,0xdf1daf1813df1eaf,0xbf10d06f682df0f2,0xf146f782df5164f1,0x851585c15482df83,0x5b1cf1cf1ab5b15c,0xcf15b5b15b1cf1cf,0xcb5b1cf1cf5b1cf1,0x582df15b74f881cf,0x2df1882df2e10bf1,0x682df1bf14b18118,0x2dfc32dfb32df06f,0xf81f982df382dfd3,0x74f874f874f74ffa,0xf1a82df174ff72df,0x4f874f874f818148,0xd0df5521d552b7f7,0xe2df252913df252e,0x52053df55244f55e,0x26d1e52552523df5,0xdf9b229b233df1e5,0xd0df9bed0df9bed0,0xdf0e529bed0df9be,0x2df1e5ed0df52ed0,0xf7f2092df234f2f8,0x92df192df25252e2,0xe5d4f1e52faff5f2,0x525392df52e82df3,0xf84f5c0e520e522e,0x92df5c84f84f5cd1,0xdf5c0e6dc92df5cf,0xa2df5c1a2df5c6a2,0x3a2dfc9f5c863df9,0xf84fd1f84fd1f84f,0x4fd1f84f84fd1f84,0x84f84fd1f84fd1f8,0x92dfd1f84f84fd1f,0x892dfb62df4a2dfb,0x2bf08f7a2dfd92df,0xa92df61faa2df16f,0xff32df8a2df0a2df,0x3fba2df2a2dff72d,0x7f26f5a2dfe82df0,0xd31d6b4a0df301f7,0x6feb2df24a0df6b1,0xdf88f366f6b2df37,0xb2df15f3253dfab2,0xf3963df253713df8,0x36d586f7b5c35293,0xf6b5bf5c9b2df7b5,0x6b36b4a0df224a0d,0xb4a0df6b4a0df33b,0x4a0df9b6b4a0df26,0xb86f7b6b4a0df6c2,0x2dfeb2df26b2df36,0xb2dfe62dfd62dfc6,0xf327b27b2e218f27,0xf32398f30bf3bb2d,0x892df86f386f7b86,0x86f2a5fdb2df286f,0x8b286f7b286f7b7b,0x1d11d5b6a0df10af,0xf90dfb1f16a0df5b,0xf1733df6c2df88f1,0x2df11f2df3c2dfda,0x2f1a63df25109f4c,0xdf15c851585c152d,0x6a0df16a0df226a0,0x215b5b15b6a0df5b,0xb26a0df9b5b6a0df,0x15b1a0df886a0dfc,0xdf12f62df1ac2df2,0x822df5af1b1f14c2,0x212c2df2125c2df1,0xf21042df7c2df121,0xdf81a0df291f8c2d,0x2df12bf1a0df81a0,0x21a0df828181219c,0xdf5521d552d5f8b,0x2833df552a9f52dd,0x353df0e52fe2df55,0xdf203df0e52573df,0x1e526d1e52552303,0xdd0df6b226b413df,0x6bdd0df6bdd0df6b,0xdd0df0e526bdd0df,0x2fc2df1e5dd0df52,0x1d2df0d2df2072df,0x52522c2df2922df2,0x2d2df52520e552f2,0x2182df142df3d2df,0x2df52a92df2e5255,0xbf35525522e5254d,0xbf41d3dbf1b1d1bd,0xb1bdbf34dbf1b1bd,0xbfdbf1ab1b13dbf3,0xdbfbb1bdbfdbf1bd,0xb2f172df41b66f77,0x15e2df386f6b2df3,0x31e2df13af3453df,0xf42f3b63df8e2df5,0x36d566f75c352e2d,0xdf4e2df5c3e2df75,0xdf4de2dfce2df6e2,0xdf414146b2df3172,0xdf37474fc2df49e2,0x82df3ae2df3137e2,0x1b92df66f366f73f,0x4b171d52df1be2df,0xf4e5f66f766f766f,0x25f1b1d25f1d1b25,0x5f41d44b2df3b2df,0x5f1b25f425f1b1b2,0xf125f5b1b25f11b2,0xb1b25f25f1b25f25,0x22df41b09f7725fb,0xf5f2df5e2df4cbfa,0x2df0c2dfeaf4e33d,0xf541a0df4c2df11c,0x73df9bfcf2df8f2d,0x5dd2dfcd2dfccf41,0x46d509f75c4ed2df,0xf40e2df5cfd2df75,0x2df272df4b8f6f2d,0x22df4003dfa8f17b,0x2df2f2df44c2df1a,0x4741d2df0d2df49f,0x42df7f2df3f2df17,0xfaf2df4f2df128f2,0xf709f709f092df13,0x2dfbf2df1d92df09,0xf8171e52df87f1ef,0x55443f09f709f709,0xdf422454311df51d,0xb1b11b311df1b311,0x1df52311df0e521a,0xf554ad0df541e531,0xf154fb2df554043d,0x4552cc2df154653d,0x24bd2df1e546d1e5,0x5c2df1412f2df424,0x2425452545903df2,0x5255218af803df15,0xe525151215116f2e,0xbebf31ab5b10e520,0xbebf31d3ebf5b1d5,0xf5b5bebf13ebf3b5,0xbfebf5bebfebf1eb,0x35b64f88ebfcb5be,0x72df1d33df15e2df,0xf2df1316bf388f3d,0x1d13df11b22df113,0x9d82f34b1812d2df,0xdfe13df5374f1bf1,0x1f3373dfd63df123,0xb2df5fa2dfea2df7,0xdf8536d564f85c30,0x3dfd8f2b2df5c1b2,0x31bf182f3323df22,0x4f864f3192df3e8f,0x6f164f0a2df64f36,0x64f864f8181fcf13,0x5533b229bc7f64f8,0x33b3b353211df51d,0x523b211df3b211df,0xe5211df52211df0e,0x3c72df2f33df2531,0xf24f2df3372df235,0xdf5325252e2d22d,0x2df553c53df55317,0xf1e536d1e53552c8,0x382df3823df3da2d,0x5355352535923df5,0x25521e525522a2df,0xdfd0f6b2d0f26b55,0xdf6b6b270df6b270,0x1d6b270df21d2270,0xf26b270df6b270df,0x6c2270df9b6b270d,0xdf6b76f7b6b270df,0x2dfde2dfce2df6e2,0x6f2eb2df2b72df57,0xf2b8f6f2dfeb2df8,0x27b1e2ac2df2f22d,0xb72dfb2f572df27b,0x582df38f143df6bf,0x76f76f272f243df2,0xf4a2df76f7b76f7b,0x33dfa33df933df76,0xfbaf263df2c33dfb,0xdaf2952df852dfdc,0x7b52d3f2e63df252,0x343df25c257b525c,0xb276f7b7b76f205f,0xdf1221f3f8b276f7,0xd5515bbd0df5bbd0,0xbbd0df151bd0df51,0xdf0e521bd0df5b5,0x21211e5bd0df52bd,0x51832df1553df151,0x3df55121212122e1,0xdf7bf151552df5b5,0x5a2df2e525521a42,0x6d1e515520e0df51,0x525158bf568f1e51,0xdf12215525525151,0xb6b16bcd0df6bcd0,0xd0df21d2cd0df11a,0xdf9b6bcd0df21d1c,0xf7b6bcd0df6c2cd0,0xdfa8f121216bf90d,0xdf1b1f1632df1003,0xf121212121b1f1a0,0x723df11d42df753d,0xd82df115f2263df2,0xbf90df257f853df2,0x2dff90df7bf90df7,0x53df1632dfcbf17a,0x63df2514b17b1219,0x51525c152802df1f,0x4f8b2f90df7b25c2,0xf1d0e30f1dce30f0,0x2df1e0d30f0d3e30,0xb2df672df143df7e,0x132df753df7f2dfb,0xf703df603df7c2df,0x7fc12df263dfd53d,0x803dfec2dfdc2dfd,0xe0d3d2dfa3fe53df,0xaf323df223dfd8f1,0xdf06f682df352dfa,0xdf823df06f74f682,0xf2e0d292dfe4ff53,0xbf352df9daaf8a2d,0xd062df33f063df7,0xabf163df5a53df1e,0x5c0d5e7fa02dfe3f,0xdf2e0d5c0d50d50d,0x9f6ba9f6b226b712,0x9f26ba9f6ba9f6ba,0x1d0a9f6b2a9f00a,0xa9f55a9f01d6ba9f,0x2df2872df29e2df0,0x5903df22332df29f,0x3df05205525280f0,0x82df052dfe53dfd1,0xd23dfc23df20028,0xdf492df93f0e63df,0xa2df05011df50592,0xf162df20273df02a,0xf63df0943df843d,0x55058f362dfd2f,0x11df0080fad0df,0x5c050505c0812df0,0xfbd44fbd44fbd44f,0xf5bd44fbd44fbd44,0xd044f44f544f0044,0xf5544f01dbd44f01,0x2df243dfae2df044,0xf853dfaf2df98f97,0x3df50058c2df432d,0x2f0e63df0d03dfc0,0xe8f05506d2df3bf3,0x5982df152dff53df,0x5002e5f4f05923df,0xf050ba2df050c0df,0xa43df262df50473d,0xcaf83f0abf0b43df,0xf170df00550662df,0xc0df00c0df0f4,0xc0df05c00c0df1af,0xfc9f5cd9f0506d50,0x4fcd54fcd54fcd54,0x4f5cd54fcd54fcd5,0x1d054f54f554f005,0x4f5554f01dcd54f0,0x72df343dfbe2df05,0xef2dfbf2dfdb2dfa,0xf732df532df953df,0x2df50273df059c2d,0xf013dfc8fe03df4d,0xdf11f0f63df0113d,0x2df9d2df8d2df7d2,0xdf063df36f0550ad,0x473df05a82df252,0xf23dfe23df392df5,0x2df692dfbcf0abf0,0xf526f050a0df5079,0xf005502e597f058b,0xdf00a0df097f0e0d,0x2df0a0df2af000a0,0x5c050505c0b1]) Qo VF VI rfl (by decide+kernel)
def VW:=toC16 RG
theorem VJ:26=RG.length:=rfl
def Ur:=[Iq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem Us:LevelN true Ql 10 Ur:=levelStep_fast (nl:=26) (nx:=VW) (decHints Qr 38 [0x3f1e6d1d6d00fe1d,0xd4f80fe0fd2ff2fa,0xf11f91f71f61fc9f,0xfd9f03fe2f1e6d52,0x6dccfbcf13fc4f42,0x3f32f62f81fb0f2e,0x83f6e6d9]) Qo VG VJ rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem AB0:LowN true Qm Ql 11:=lowSearch Qn Us (by decide+kernel)
def T_raw : Nat := 16188437396929961984
def wit : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [13, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := Ql) (V := 13) (p0 := 33) (p1 := 49) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) Qn (by change LowN true Qm Ql 11; exact AB0) h hlt
end PEqualNP.Outside.V_meta_127198__k13

theorem PEqualNP.Outside.V_meta_127198__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16188437396929961984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127198__k13.upper, PEqualNP.Outside.V_meta_127198__k13.lower⟩
