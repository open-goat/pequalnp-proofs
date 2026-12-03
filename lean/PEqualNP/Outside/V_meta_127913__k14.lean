import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127913__k14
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,rest)
  else match rest with
   | []=>none
   | i::tl=>
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h;exact ⟨h1,h0,h2,h3⟩
   · split at h
     · cases h;exact ⟨h2,h0,h1,h3⟩
     · split at h
       · cases h;exact ⟨h3,h0,h1,h2⟩
       · cases rest with | nil=>cases h | cons i tl=>
         dsimp only at h;split at h
         · cases hg:aa8 (toC16 t.cuts) i with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
         · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · exact k7o_ok h1 ‹_›
   · split at h
     · exact k7o_ok h2 ‹_›
     · split at h
       · exact k7o_ok h3 ‹_›
       · cases rest with | nil=>cases h | cons i tl=>
         dsimp only at h;split at h
         · cases hg:aa8 (toC16 t.cuts) i with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
         · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xaaa0aaa0aaa0aaa0ccc0ccc0ccc0ccc05550555055505550ffccffccffccffccfff00000fff000003330333033303330fcfcfcfcfcfcfcfcfff0fff0fff0fff0,0xaa00aa00aa00aa0000fc00fc00fc00fcaaa00000aaa00000eeeeeeeeeeeeeeee33003300330033003030303030303030fffcfffcfffcfffcfff0fff000000000,0xfafafafafafafafa0f0c0f0c0f0c0f0c00f000f000f000f022222222222222220c0c0c0c0c0c0c0cff00ff0000000000fff000000000000000cc00cc00cc00cc,0xff55ff5500000000ff50ff50ff50ff50cc00cc00cc00cc00f0f0f0f00000000000aa00aa00aa00aafafa0000fafa000050505050505050500f000f000f000f00,0xfc00fc00fc00fc005454545454545454fcf0fcf0fcf0fcf0444444444444444433333333000000008888888888888888faf0faf0faf0faf033cc33cc33cc33cc,0x50f050f050f050f0aaaaaaaa00000000ff30ff30ff30ff30dcdcdcdcdcdcdcdc5500550055005500a0a0a0a0a0a0a0a0f3f0f3f0f3f0f3f0cfcccfcccfcccfcc,0xfffc0000fffc0000eecceecceecceeccccfcccfcccfcccfc5554555455545554c0c0c0c0c0c0c0c00f0f0f0f000000003c3c3c3c3c3c3c3cffccffcccccccccc,0xf000f000f000f000444ccccc444cccccf0fcf0fcf0fcf0fceeeccccceeecccccff0cff0cff0cff0cffaaffaaffaaffaafcfcfcfcccccccccfffcccccfffccccc,0x5550fff05550fff00000fff00000fff0555000005550000000000000fff0fff0000c000c000c000caf00af00af00af000a0a0a0a0a0a0a0adddcdddcdddcdddc,0x55555555000000005544554455445544eeeceeeceeeceeec0300030003000300a8a8a8a8a8a8a8a8ddccddccddccddcc00ff00ff00000000fefefefefefefefe,0xddd0ddd0ddd0ddd02220222022202220aaa8aaa8aaa8aaa8ff000000ff0000007770777077707770ee00ee00ee00ee00cfc0cfc0cfc0cfc0f0c0f0c0f0c0f0c0,0x323232323232323200ee00ee00ee00ee000ccccc000ccccccceecceecceeccee0ff00ff00ff00ff0aa88aa88aa88aa88fcccfcccfcccfcccecececececececec,0xf5f0f5f0f5f0f5f0fffcfffccccccccc888c888c888c888cfcfcccccfcfcccccf2f2f2f2f2f2f2f21110111011101110d0d0d0d0d0d0d0d0faf00000faf00000,0xfafafafa0000000088aa88aa88aa88aa888a888a888a888a44cc44cc44cc44ccbbb0bbb0bbb0bbb000000000fff0000054fc54fc54fc54fccfcfcfcfcccccccc,0xfafa000000000000ffc0ffc0ffc0ffc00e0e0e0e0e0e0e0efaf0faf000000000fef0fef0fef0fef0fffcfffc0000000030f030f030f030f0bbbb0000bbbb0000,0xaa00aaaaaaaaaa3330333000000000fcfcfcfc00000000fffccccccccccccc0404cccc0404cccc0030003000300030fefcfefcfefcfefc00f000f0fff0fff0,0xffccffcc00000000fffafffafffafffa444c444c444c444c66666666666666660f0f00000f0f0000eee0eee0eee0eee0c0ccc0ccc0ccc0cc3310331033103310,0xcececececececece3322332233223322dd00dd00dd00dd00333c333c333c333cfff00000ffff0000ff30ff3000000000fffc000000000000aaaa0000aaaa0000,0xdcfcdcfcdcfcdcfc03fc03fc03fc03fccc0ccc0ccc0ccc0cffdcffdcffdcffdcff33ff3300000000aaa80000aaa80000bbbabbbabbbabbba00ff000000ff0000,0xff550000ff550000fefe0000fefe00003330000033300000cf00cf00cf00cf00ff22ff22ff22ff22030c030c030c030cff500000ff500000f4f4f4f4f4f4f4f4,0xc0f0c0f0c0f0c0f0fff50000fff50000000f000f00000000cfcfcfcf0000000030c030c030c030c0fffccccc444cccccffeeffeeffeeffee0f0c0f0c0c0c0c0c,0x55550000555500000d0c0d0c0d0c0d0cfefeccccfefeccccfc0cfc0cfc0cfc0cf8f8f8f8f8f8f8f800fe00fe00fe00fecccfcccf000000007070707070707070,0xffffff00ffffff0033f033f033f033f0020202020202020288cc88cc88cc88cc5450545054505450ff0fff0f00000000faf0f0f0faf0f0f0ccf0ccf0ccf0ccf0,0x323032303230323000f000f0f0f0f0f0ff50ff50000000000000fff0fff0fff0555ccccc555cccccfffccccc000000004440ccc04440ccc0eee0ccc0eee0ccc0,0xfff0fff0f0f0f0f0cc30cc30cc30cc30ff3cff3cff3cff3cddddddddcccccccc7774777477747774f3fcf3fcf3fcf3fcfdfcfdfcfdfcfdfcffccccccffcccccc,0xbbaabbaabbaabbaaffdd0000ffdd00001110333011103330f0faf0faf0faf0fa0000fafa0000fafaf0f00000f0f0000000ec00ec00ec00ec4c4c4c4c4c4c4c4c,0x5554444455544444aaa0aaa0aaaaaaaa22aa22aa22aa22aa003c003c003c003c8c8c8c8c8c8c8c8c00cc00cccccccccc000fffff00000000ffa0ffa0ffa0ffa0,0xe0e0e0e0e0e0e0e0fffa0000fffa0000aeaeaeaeaeaeaeaeaf8caf8caf8caf8c0330033003300330eeeecccceeeeccccaaaeaaaeaaaeaaaefaf8faf8faf8faf8,0xf000f00ff00ff00aa22aa22aa22aa22222a222a222a222aaa00aa0000000000dddcccccdddcccccaaac000caaac000c555cfffc555cfffc000ccccccccccccc,0x500050005000500c3c0c3c0c3c0c3c0f300f300f300f300000a000a000a000abb00bb00bb00bb00ff44ff44ff44ff44fdf0fdf0fdf0fdf0cc40cc40cc40cc40,0xccc0ccc0fff0fff0c030c030c030c030c300c300c300c3003c003c003c003c00000aaaaa000aaaaadcd0dcd0dcd0dcd0aaa2aaa2aaa2aaa2fff30000fff30000,0xae0cae0cae0cae0c0f3c0f3c0f3c0f3c33fc33fc33fc33fc3332333233323332ccffccccccffcccc0500fff00500fff0cccfcccfccccccccfff0fff0ff00ff00,0xa2a2a2a2a2a2a2a2fffcfffcfcfcfcfcffddffdd00000000cc44cc44cc44cc44aaa22222aaa22222545cfcfc545cfcfc5f005f005f005f000022002200220022,0xfffc0000fffcccceccceccceccce545c545c545c545cb0b0b0b0b0b0b0b00303030300000000f030f030f030f030ffffffff00aa00aaa0aaa0aaa0aaa0aa,0xfc00fc00cc00cc8880888088808880aa00aa00ff00ff00afa0afa0afa0afa00f0a0f0a0f0a0f0aaaeeaaeeaaeeaaeea0f0a0f0a0f0a0f0fc54fc54fc54fc54,0x7700770077007700f500f500f500f500ff54ff54ff54ff54fafaf0f0fafaf0f0babababababababaf8fcf8fcf8fcf8fc0000ff500000ff50fff44444fff44444,0xbbb8bbb8bbb8bbb80ccc0ccc0ccc0cccf050f050f050f050dddddddd00000000222222220000000000fc00fcfcfcfcfc5050f0f05050f0f0f4fcfcfcf4fcfcfc,0x5554fffc5554fffc5500ff005500ff00a8fca8fca8fca8fc7350735073507350ff0aff0aff0aff0a5454444454544444999a999a999a999a555c555c555c555c,0xf0fcf0fc00cc00cc303c303c303c303c5f505f505f505f50fffccccc000cccccfffc000c000c000c555ccccc444ccccc50dc50dc50dc50dcdfccdfccdfccdfcc,0x33003300000000f000f000ff00ff00aaafaaafaaaaaaaa000c000cccccccccfff5fff500000000aaa0aaa0000000008c0c8c0c8c0c8c0cfffc0000cccc0000,0x1010101010101010f7f0f7f0f7f0f7f0fff8fff8fff8fff8aaacaaacaaacaaaceeeaeeeaeeeaeeea4440444044404440fe00fe00fe00fe00ff0fff0fff00ff00,0x5f4c5f4c5f4c5f4cffecffecffecffecbbba0000bbba00000303000003030000fcfc0000fcfc0000ab00ab00ab00ab0055aa55aa55aa55aa0504050405040504,0xec00cc00ec00ccfefcfcfcfefcfcfcbbb03330bbb03330ff04ffccff04ffcc3f003f003f003f00aaccaaccaaccaacc0e0c0e0c0e0c0e0c00fa00fa00fa00fa,0x3030303000000000ccc00000ccc00000ff11ff1100000000aaa00000aaaa0000040ccccc040cccccfefcccccfefccccc5a5a5a5a5a5a5a5aff4cffccff4cffcc,0xf000f0000000000a0a0a0a0aaaaaaaa00cf00cf00cc00cc3f303f303f303f305f5f5f5f00000000aaa8aaa888888888888ccccc888ccccccffccffccffccffc,0xf5f0fff0f5f0fff0acacacacacacacacfac8fac8fac8fac8bbb00000bbb0000051505150515051500f0e0f0e0f0e0f0efaff0000faff0000ff10ff10ff10ff10,0xdc00dc00dc00dca0eca0eca0eca0ec1100110011001100f2f0f2f0f2f0f2f0f4fcf4fcf4fcf4fcfcc0fcc0fcc0fcc0efccefccefccefccfd00fd00fd00fd00,0xfcdcfcdcfcdcfcdc5c5c5c5c5c5c5c5caaa88888aaa888889990999099909990ff88ff88ff88ff880c0e0c0e0c0e0c0e55cc55cc55cc55cc040c040c040c040c,0xaa00aa00aaaaaaaaff55ff55ff00ff0000aa00aa0000000055ff55ff00000000ffd0ffd0ffd0ffd0ff03ff030000000055540000555400003f3c3f3c3f3c3f3c,0xf0c0c0c0f0c0c0c000f0000000f0000ff02ff02ff02ff02565656565656565657005700570057004544454445444544fffc000cfffc000c000a000aaaaaaaaa,0xf0a0f0a0f0a0f0a0fa00fa00fa00fa003333000033330000aa02aa02aa02aa02f5c4f5c4f5c4f5c4afaaafaaafaaafaa555a555a555a555af5f4f5f4f5f4f5f4,0xfcf4fcf4fcf4fcf4faf0000000000000aaa00000aaaaaaaafff5555500000000c33cc33cc33cc33c0500fff0fff0fff0000cfffcfffcfffcffffccccffffcccc,0xfc30fc30fc30fc3030fc30fc30fc30fcffffffff00cc00ccf0c0f0c0c0c0c0c05554555444444444ff50ff00ff50ff00882288228822882200000000fffc0000,0xfc00ff00fc00ff00cccfcccccccfccccff505550ff505550c8c8c8c8c8c8c8c80c0c0c0ccccccccc0fff0fff00000000cfcccfcc0000000000f000f000000000,0xfefefcfcfefefcfc31303130313031300cae0cae0cae0caefcfefcfefcfefcfe55f055f055f055f0cdc0cdc0cdc0cdc0ffe0ffe0ffe0ffe0cdcccdcccdcccdcc,0xfc00cc00fc00ccff4cff4cff4cff4c0cc00cc00cc00cc0fff0f0f0fff0f0f0ffcc0000ffcc0000fffcfcfcfffcfcfc03f003f003f003f0aafeaafeaafeaafe,0xf0ccf0ccf0ccf0cc0fcc0fcc0fcc0fcc5070507050705070ffa8ffa8ffa8ffa8ffaaff00ffaaff00dc50dc50dc50dc50ff32ff32ff32ff32fff2fff2fff2fff2,0x4444cccc4444ccccaaa0fff0aaa0fff06660666066606660dcdcfcfcdcdcfcfcfefecccc0404cccc3320332033203320cccccc00cccccc00aa00ff00aa00ff00,0xbbb30000bbb300002288228822882288aaa0aaa0fff0fff00f050f0500000000af0faf0f0000000000fa000000fa0000fffcfffc000c000cfff5000000000000,0xcfcccfcccccccccc0f0c0f0cffccffcc00000000ff30ff3088a888a888a888a8cfcccfccffccffccaaf0aaf0aaf0aaf0ff70ff70ff70ff70aaaeeeeeaaaeeeee,0xfaeafaeafaeafaea0000fef00000fef010fc10fc10fc10fc0300333003003330feaafeaafeaafeaaf0fff0ff00000000fffafffa00000000ccfcccfcfcfcfcfc,0x4454445444544454fafefafefafefafe0404040404040404fbf0fbf0fbf0fbf0fff4fff4fff4fff455444444554444440000fefe0000fefeff04ff04ff04ff04,0xfcfcf0f0fcfcf0f05566556655665566ff300000ff3000005554545455545454faf2faf2faf2faf2aaafaaaaaaafaaaaecfcecfcecfcecfc55fc55fc55fc55fc,0xaafaaafaaafaaafaf3f2f3f2f3f2f3f2fca8fca8fca8fca840cc40cc40cc40cc008c008c008c008cfdccfdccfdccfdcc00ce00ce00ce00cefefafefafefafefa,0xff00cc00ff00cc0000ff000000ff000f0f0f000f0f0f00eeaaeeaaeeaaeeaacccc0000cccc0000aa08aa08aa08aa085544ffcc5544ffcc5d0c5d0c5d0c5d0c,0x333cfffc333cfffc333c000c333c000ccfc0cfc0fff0fff0fcdcfcdccccccccc73dc73dc73dc73dcfff0ccc0ccc0ccc00aaa0aaa0aaa0aaaa2a0a2a0a2a0a2a0,0xaf0caf0caf0caf0c50fc50fc50fc50fcffdcffdccccccccc008c008ccccccccc00fe00cc00fe00ccfa000000fa0000000504ffcc0504ffccfff4fff444444444,0xf0f2f0f2f0f2f0f2bbeebbeebbeebbee00fc00fcfffcfffc03000300ff00ff00ddd0ddd0ccc0ccc0f050f05000000000af0faf0faa00aa00238c238c238c238c,0xdddcdddcccccccccfffa0000aaaa0000aaafffffaaaaaaaafffaaaaa00000000ffc0ffc0ccc0ccc0bbbabbba00000000c00cc00cc00cc00ca0b0a0b0a0b0a0b0,0xffdc0000ffdc0000a8a0a8a0a8a0a8a07744774477447744773077307730773073707370737073700f3c0f3c3c3c3c3ccfc0cfc0ccc0ccc05550000055550000,0xcf0ccf0ccf0ccf0cf3c0f3c0f3c0f3c0faf0faf0fff0fff0faf0faf0f0f0f0f0fefcfefccccccccc00000000faf0faf02320232023202320ffdcffdc00000000,0x555f555f00000000fc00fc00cc00cc0000300030f0f0f0f0fffcfffcf0f0f0f0ffcfffcf00000000ccffccffccccccccff0cff0c0c0c0c0c3f0c3f0c3f0c3f0c,0xfffcfffcffccffccccc0ccc0ccccccccccfcccfccccccccc5550555000000000fffafffaaaaaaaaafffaaaaafffaaaaaccc4ccc4ccc4ccc4ccc8ccc8ccc8ccc8,0xbb10bb10bb10bb10ee40ee40ee40ee4005005550050055502a2a2a2a2a2a2a2ac0c0c0c0cccccccca0a0a0a0f0f0f0f0f5f5f5f5000000000a0a0a0a00000000,0xaa0caa0caa0caa0cafacafacafacafaceefeeefeeefeeefef1f0f1f0f1f0f1f0fafcfafcfafcfafcff03ff00ff03ff00a8aca8aca8aca8acfc50fc50fc50fc50,0xaaa0aaaaaaa0aaaafc00fcfcfc00fcfc00fcfcfc00fcfcfcaaaf0000aaaf00007754775477547754f5f5f0f0f5f5f0f0dddcfffcdddcfffc5454fcfc5454fcfc,0xefeeefeeefeeefeeff110000ff110000f0fef0fef0fef0fecfcfcccccfcfcccc3330fff03330fff0ff330000ff33000055545544555455440c0f0c0c0c0f0c0c,0x5510551055105510550455045504550400ae00ae00ae00ae03020302030203022300230023002300fbfafbfafbfafbfafaaafaaafaaafaaafefeeeeefefeeeee,0xf000ff00f000ff00ff0fff00ff0fff000f00ff000f00ff00fff0ff00fff0ff000f0000000f000000cfcccccccfccccccf0fff0f0f0fff0f0fffcffccfffcffcc,0xffdd0000000000000000fffcfffcfffcfff0fff00000fff0bbb0bbb0000000003333330033333300ffffffccffffffccf0f0c0c0f0f0c0c0fffff0f0fffff0f0,0xff3cff3c000000002230223022302230dc00dc00dc00dc00fefecccc000000004440fff04440fff022cc22cc22cc22cc222e222e222e222efff3000000000000,0xb8b8b8b8b8b8b8b8333c333c000c000c777c777c777c777c1144114411441144f0d0f0d0f0d0f0d0f0e0f0e0f0e0f0e0ff30ff3030303030ff5fff5f00000000,0xbb33bb3300000000fefcfefc00000000fefc0000fefc0000fa50fa50fa50fa50fa32fa32fa32fa3200000000fffcfffc22f222f222f222f2ddc0ddc0ddc0ddc0,0xfc00fc0000000000a000a000a000a00ffc0ffc0ffc0ffcfefefefe00000000aa88aa8800000000ba30ba30ba30ba30eecceeccccccccccc8c0c8c0c8c0c8c0,0x220022aaaaaaaaf0c0f0c0ffccffcca0a2a0a2a0a2a0a2f3f0f3f000000000aa20aa20aa20aa20f00cf00cf00cf00cfffc0000fcfc000000f0000000f00000,0x220022002200220020202020202020200030003030303030f0fcf0fcfcfcfcfcff0cff0cffccffccfcf0fcf0fff0fff0fcf0fcf000000000a0a8a0a8a0a8a0a8,0xf0f3f0f300000000aa0aaa0aaa0aaa0a8a8a8a8a8a8a8a8a0cfc0cfc0cfc0cfc3300330000000000f5f5f5f5f0f0f0f0cc88cc88cc88cc88a0a0a0a000000000,0xfe54fe54fe54fe5400ac00ac00ac00acfefe0404fefe04040504fffc0504fffcfe10fe10fe10fe105750575057505750eaeaeaeaeaeaeaea0a0a0a0aaaaaaaaa,0xff0eff0eff0eff0efcf0ccc0fcf0ccc0fafe0000fafe0000fafb0000fafb0000f0fcfcfcf0fcfcfcaaac888caaac888c00fcfffc00fcfffceeefcccceeefcccc,0xaafcaafcaafcaafc0000faf00000faf0fafe00ccfafe00cc44f444f444f444f411ee11ee11ee11eeaabaaabaaabaaabaee0eee0eee0eee0e1f0c1f0c1f0c1f0c,0xfffc00ccfffc00ccceccceccceccceccfffcf0f0fffcf0f045404540454045400300ff000300ff00fffafff0fffafff055fa55fa55fa55faffeeccccffeecccc,0xe000e000e000efffefffefffefffe0f00fff00f00fff0f8faf8faf8faf8fabbbf0000bbbf0000f4f0f4f0f4f0f4f0f3f0fff0f3f0fff05150555051505550,0x4f444f444f444f440f040f040f040f04ffeeeeeeffeeeeeeffaaaaaaffaaaaaaafafaaaaafafaaaae0eee0eee0eee0eefeeefeeefeeefeee10f010f010f010f0,0xddddccccddddccccffeeffccffeeffcccfcecfcecfcecfce00540054005400540ace0ace0ace0aceffceffceffceffceccfeccfeccfeccfefeccfeccfeccfecc,0x50545054505450540a020a020a020a020a0e0a0e0a0e0a0eafaeafaeafaeafae0a080a080a080a08fcfffcfcfcfffcfcabaaabaaabaaabaa5540554055405540,0xf0f0fff0f0f0fff0cc88cc00cc88cc000fff00000fff000000330000003300001111000011110000eeee0000eeee000044554444445544445444544454445444,0x545ccccc545cccccc8cc000cc8cc000c0a2a0a2a0a2a0a2a33023302330233020000cccc0000cccc000000cc000000ccaaaa8888aaaa88880000aaaa0000aaaa,0xccccfffcfffcfffcfffccccc000c000c888c000c888c000cfff0333033303330555cdddc555cdddc666c666c666c666cfffc00cc00cc00ccfefccccc040ccccc,0xfbf03330fbf03330fef0ccc0fef0ccc06664666466646664ddd8ddd8ddd8ddd888b888b888b888b8f6f0f6f0f6f0f6f0f6f6f6f6f6f6f6f6cccc000c000c000c,0x54fc54fc44cc44ccbe3cbe3cbe3cbe3c143c143c143c143c54fc54fcfcfcfcfcfafcfafc00cc00ccfefcfefc44cc44cc23dc23dc23dc23dcfefecccccccccccc,0x2aa02aaaaaaaaaa000cfcfc000cfcfcff54ff5400000000fefe00000000000054fc54fc00fc00fc00aa00aafffafffaff57ff570000000000a000a0fff0fff0,0xfff50000fffa000000000000555c555c444c444cdddedddedddeddde000cffcc000cffccaa880000aa880000cc22cc22cc22cc22fffc0c0cfffc0c0c,0x8f888f888f888f8800000000fffcccccff30ff3033303330ff0cff0c000c000cf0fcf0fc000c000caaa20000aaa200000f0c0f0cfffcfffcaaacaaac888c888c,0xddd0ddd0fff0fff020fc20fc20fc20fc2f0c2f0c2f0c2f0c00f200f200f200f2fef0fef000000000fef00000fef00000ece0ece0ece0ece088f888f888f888f8,0xefecefecefecefec1300130013001300ff13ff1300000000ec00ec00ec00ec0080cc80cc80cc80ccbbbb000000000000b3b0b3b0b3b0b3b02f222f222f222f22,0xc8c80000c8c80000323a323a323a323a5f4c5f4c4c4c4c4cdfdcdfdcdfdcdfdc505c505c505c505cb3a0b3a0b3a0b3a0ececececccccccccffecffececececec,0xfaf00000ffff0000040c040ccccccccc00000000faf0000050500000505000001030103010301030e0c0e0c0e0c0e0c0cececececccccccc3232000032320000,0xcceecceecccccccc0c8c0c8c0c8c0c8c3032303230323032fcecfcecfcecfcecccaaccaaccaaccaa33aa33aa33aa33aaa800a800a800a800eac0eac0eac0eac0,0x2828282828282828faf00000fff000003311331133003300ffa0ffa0fff0fff0ececececfcfcfcfca8a8a8a888888888a8a8a8a80000000000a800a800a800a8,0xae00ae00ae00ae00ffcfffcfcccccccc3330333033003300fc00fc00fcfcfcfc03ff03ff00000000fc00fc000000000002aa02aa02aa02aa8282828282828282,0xfffc0000ffcc0000554c554c554c554cfaf8faf800000000faf80000faf800000c0f0c0f0c0c0c0caeacaeacaeacaeacf330f330f330f3305d005d005d005d00,0xfffcfffc00cc00cc0fcf0fcf00cc00ccaaecaaecaaecaaecfaf20000faf2000050d050d050d050d0a0e0a0e0a0e0a0e03330333030303030cf00cf00cc00cc00,0x30003003300330020222022202220228a888a888a888a88a8aaa8aaa8aaa8aa3030303033303330cccacccacccaccca333a333a333a333affc0ffc0fff0fff0,0xeecceecc000000000a000a000a000a001313131300000000ecececec0000000022ee22ee22ee22eebb88bb88bb88bb88f8f0f8f0f8f0f8f0aaa8aaa8a8a8a8a8,0xffa2ffa2ffa2ffa2ff03ff03ff00ff00fffcfffcff00ff00ccffccff000000003311331100000000f3a2f3a2f3a2f3a2050f050f000000001133113300000000,0x33033303000000000333033300000000ff33ff33ff00ff00c0c0c0c0f0f0f0f088888888aaaaaaaaf0f3f0f3f0f0f0f00f0c0f0c000000000f3f0f3f00000000,0xbbbcbbbcbbbcbbbcb8bcb8bcb8bcb8bcfafe000cfafe000cfefe000efefe000efcccfcccffccffccccfcccfc00000000fcccfccc000000003033303300000000,0x500fffa0500fffa44744474447444744744474447444744fefe4444fefe44441e1e1e1e1e1e1e1e4466446644664466fe30fe30fe30fe304646464646464646,0x55ee55ee55ee55eeddfcddfcddfcddfcf5fcf5fcf5fcf5fc050c050c050c050c11301130113011305350535053505350ffacffacffacffacfd0cfd0cfd0cfd0c,0xaafe00fcaafe00fcfefe5454fefe5454a8fc00fca8fc00fc31303330313033300d0c0f0c0d0c0f0cfdfcfffcfdfcfffc333233303332333005040f0c05040f0c,0xaaab0000aaab000002fe02fe02fe02fefe0efe0efe0efe0e5754575457545754bbba3330bbba3330fffa5550fffa5550ffee5544ffee5544f5f4fffcf5f4fffc,0x5050555050505550fafff0f0fafff0f0055005500550055055545550555455507750775077507750aa8caa8caa8caa8c0000faf80000faf8eeceeeceeeceeece,0xeeffeeeeeeffeeee00eeeeee00eeeeee0e0eeeee0e0eeeee0eee0eee0eee0eeeffff00eeffff00eeef00ef00ef00ef00cfc0ccc0cfc0ccc0fff05550fff05550,0xffbaffbaffbaffbaffaeffaeffaeffaeffeaffeaffeaffea0000fffa0000fffaf444f444f444f4440b000b000b000b0000f400f400f400f4ee00eeeeee00eeee,0x1000100010001005400540054005400d5c0d5c0d5c0d5c0eeffcccceeffccccddccccccddcccccc080c080c080c080c2030203020302030ccddccccccddcccc,0xaa88ffccaa88ffccfaf0fff0faf0fff0eeccffcceeccffcc00dd00cc00dd00ccddccffccddccffcc00ee00cc00ee00cc0e0e0c0c0e0e0c0c7530753075307530,0xfffcfff0fffcfff0f0c0ffccf0c0ffcc0f0cffcc0f0cffcc0f0c00000f0c00000000ff300000ff30baba0000baba0000fffcff00fffcff00ff030000ff030000,0x5050000050500005f5f00005f5f0000dddd0000dddd0000fcccffccfcccffcc00cf00cc00cf00cccfccffcccfccffccfcffccccfcffcccccccf0000cccf0000,0x55000000550000000055000000550000ffaa0000ffaa00000050005000500050004400440044004455ff000055ff0000afaf0000afaf0000f5f50000f5f50000,0x3300ff003300ff00ffccff00ffccff00eeeeaaaaeeeeaaaaccff0000ccff00003300000033000000cfcf0000cfcf0000ff55ff00ff55ff00aaff0000aaff0000,0x5f5f5f005f5f5f000b0a0b0a0b0a0b0a3b0a3b0a3b0a3b0aaaffaaaaaaffaaaa0c0ccccc0c0cccccfafaaaaafafaaaaaf0ff0000f0ff0000ff0f0000ff0f0000,0xf0f0fafaf0f0fafaa0a0a0aaa0a0a0aa0a0a0a000a0a0a004444440044444400888888008888880000ffff0000ffff00a0f000f0a0f000f0f5f5f500f5f5f500,0xaaaaaa00aaaaaa00ff000f00ff000f00ff00fff0ff00fff000ff00f000ff00f0ff00f000ff00f000fffff000fffff000ff005500ff005500ff00ffaaff00ffaa,0xfdecfdecfdecfdecfe22fe22fe22fe220e2e0e2e0e2e0e2eff00ffccff00ffccffff00ccffff00cc0000ffcc0000ffcc333333cc333333cc0000f0f00000f0f0,0xcf3ccf3ccf3ccf3cff00fff0fff0fff0aaac000c888c000cff50fff0ff50fff0fff0ccc04440ccc05550ccc04440ccc0f5a0f5a0f5a0f5a03120312031203120,0xff99ff9900000000ff990000ff990000f0f6f0f6f0f6f0f60f060f060f060f06ff06ff06ff06ff0600f600f600f600f69966996699669966033c033c033c033c,0x13ec13ec13ec13ecdd30dd30dd30dd3022fc22fc22fc22fcb9b0b9b0b9b0b9b0d3d0d3d0d3d0d3d02f2c2f2c2f2c2f2c9998999899989998f9f0f9f0f9f0f9f0,0xfafe00cc00cc00ccc832c832c832c83232c832c832c832c80404fcfc0404fcfc134c134c134c134cb3ecb3ecb3ecb3eca4a4ececa4a4ecec5e5e4c4c5e5e4c4c,0x33dc33dc33dc33dc31c431c431c431c43bce3bce3bce3bcecdccfffccdccfffc05f0fff005f0fff0fbfa3330fbfa3330fefaccc0fefaccc0dcdedcdedcdedcde,0xd7c0d7c0d7c0d7c03c143c143c143c143cbe3cbe3cbe3cbe0000faf0faf0faf0363c363c363c363c1e3c1e3c1e3c1e3c3e3c3e3c3e3c3e3c339c339c339c339c,0xf2f8f2f8f2f8f2f8dc70dc70dc70dc703f3c3f3c0c0c0c0c00300030fcfcfcfc7d007d007d007d00ff82ff82ff82ff82d700d700d700d700ff28ff28ff28ff28,0x22ec22ec22ec22ec70d070d070d070d0f8f2f8f2f8f2f8f2e0b0e0b0e0b0e0b0f1f4f1f4f1f4f1f40b0e0b0e0b0e0b0eb0e0b0e0b0e0b0e0d070d070d070d070,0x333c333c0000000088828882888288822228222822282228aaaceeecaaaceeec555c444c555c444cfffcfffc444c444c888488848884888400cc00ccfffc00cc,0xcfffc000cfffcaaacfffcaaacfffcfff00000ccc000005550555044404440aaa0aaa0888088808880ccc08880ccc0ddd0ccc0ddd0ccc0ccc3ccc300000000,0xbbba00000000000022203330222033307770333077703330000a000abbbabbba000c000cfffc000c555c000c555c000c222c222c222c222cfffcfffc000cfffc,0x6060606060606068f8c8f8c8f8c8f8cfff80000fff8000003fc03fc33cc33cc6566656665666566aaacccccaaacccccfffcfffc000cccccf0fcf0fccccccccc,0x11cc11cc11cc11ccee0cee0cee0cee0c1c1c1c1c1c1c1c1c8b888b888b888b8899009900990099000066006600660066ff66ff66ff66ff666600660066006600,0xfff2fff200000000fff20000fff2000020ec20ec20ec20ecffddffddccccccccfff1fff100000000fff10000fff10000f3e0f3e0f3e0f3e0e0ece0ece0ece0ec,0x2e0c2e0c2e0c2e0cffd0ffd000000000ffd00000ffd00000f3d0f3d0f3d0f3d0d0dcd0dcd0dcd0dc2c2c2c2c2c2c2c2c02ce02ce02ce02cef2f20000ffff0000,0xffb00000ffb00000fff40000fff4000077727772777277727766776677667766dd10dd10dd10dd107676767676767676fd30fd30fd30fd300c2e0c2e0c2e0c2e,0x5f4c5f4cffccffcc5f0c5f0c5f0c5f0ca0fca0fca0fca0fcffecffeccccccccc00ec00ececececec44fc44fc44fc44fcfbf00000fbf000004f4c4f4c4f4c4f4c,0xfe0cfe0cfe0cfe0c04fc04fc04fc04fc1310131013101310a0aca0aca0aca0ac5f5c5f5c5f5c5f5c5a505a505a505a505a5a00005a5a0000a0eca0ec00cc00cc,0xc8cac8cac8cac8ca000400cc000400ccfa32fa3200000000fffeffccfffeffcc3f323f323f323f32ff32ff3200000000cfc8cfc8cfc8cfc83730373037303730,0xfffaff000000000004cccccc04ccccccfeccccccfeccccccc4c4ccccc4c4cccccececccccececcccfbfb333300000000f8f8f0f0f8f8f0f0505a505a505a505a,0x50cc50cc50cc50ccff31ff31000000000404ccccccccccccfaff00ff00000000c8cc00ccc8cc00cccdccffcccdccffcccc04cccccc04ccccccfeccccccfecccc,0x5cfc5cfc5cfc5cfcac0cac0cac0cac0cfbf30000fbf300000e0c0e0ceecceeccfefcfefceecceecceefceefceefceefcbf33bf3300000000afccafccafccafcc,0x3370337033703370f0ecf0ecf0ecf0ec0f4c0f4c0f4c0f4cbb30bb30bb30bb30ba30ba3000000000550c550c550c550cae0cae0c0c0c0c0cfefcfefcfcfcfcfc,0xf0dcf0dcf0dcf0dc0f8c0f8c0f8c0f8cccf4ccf4ccf4ccf433b033b033b033b0cc0ecc0ecc0ecc0ecce0cce0cce0cce0cc8acc8acc8acc8accd0ccd0ccd0ccd0,0xa0eca0ecf0fcf0fc5f4c5f4c0f0c0f0c888a888a0000000022202220000000005c0c5c0c5c0c5c0ccc54cc54cc54cc5433ba33ba33ba33baff5dff5d00000000,0xc3c0c3c0c3c0c3cdc54dc54dc54dc5402f202f202f202f2c2c2c2c2c2c2c2c2c0fcc0fcc0fcc0fc22202220333033307775777533303330ae0cae0cff0cff0c,0xff51ff5100000000fc0cfc0c0c0c0c0c00a800a8aaaaaaaa2232223222322232fffc0000ffff000003f303f300f000f03c0c3c0c3c0c3c0c03cc03cc03cc03cc,0x303f303f30303030303a303a303a303abab0bab0bab0bab0cfc0cfc00000000030cc30cc30cc30ccfc0cfc0cff0cff0cfffcfffc0c0c0c0c00a200a2aaaaaaaa,0xf3f00000ffff00000f030f0300000000faf2faf200000000232223222322232200000000ffdd000033ee33ee33ee33eefefafefa00000000fefa0000fefa0000,0x22202220aaaaaaaa888a888aaaaaaaaa7775777500000000dddfdddf0000000000000000fff300005551000055510000fff0fff0ccc0ccc0bbb3bbb300000000,0xeeeceeeccccccccccc0ccccccc0cccccccfcccccccfcccccc0ccccccc0ccccccfff3333300000000ffffffff000cccccfcf0f0f0fcf0f0f00030003033303330,0xffdd0000dddd0000f00ff00fff00ff0000fc00fcccccccccaaa8aaa8aa88aa88c0cfc0cfc0ccc0ccbabbbabb00000000babb0000babb0000ff50ff50ff00ff00,0xf0f8f0f8f0f8f0f80f080f080f080f0870f070f070f070f0ff08ff08ff08ff0800f800f800f800f8ff80ff80ff80ff80faf00000fafa00005554555454545454,0xf2f2f2f200000000ff20ff20ff20ff20ee22ee22ee22ee22e2e2e2e2e2e2e2e2ff88ff88888888888f8f8f8f88888888f8f8f8f888888888f888f888f888f888,0xff22ff22ff00ff00f2f2f2f2f0f0f0f000dd00dd00000000ff22ff22000000000f020f020f020f02d0f0d0f0d0f0d0f02f2f2f2f000000000d0d0d0d00000000,0xbb000000bb0000bb000000bb0000000b0b00000b0b0000ffb0ffb0ffb0ffb0ff22ff22222222222f2f2f2f22222222f2f2f2f222222222f222f222f222f222,0xa080a080a080a080eca0eca0eca0eca0ffa0ffa0ff00ff00ccecccecccecccec005f005f00000000ffa0ffa000000000eccceccceccceccc004c004c004c004c,0xa0a00000a0a0000c8fac8fac8fac8fa32fa32fa32fa32facd00cd00cd00cd000032003200320032ffc8ffc8ffc8ffc8ffa0ffa0a0a0a0a0a020a020a020a020,0x50f050f0f0f0f0f0ff8cff8cff8cff8cff0aff0aff00ff00ff0aff0a00000000ffc4ffc4ffc4ffc4cececece000000000500ff000500ff00fffaff00fffaff00,0xfaf0faf00000000f0faf0fa00000000cceeccee00000000c0e0c0e0c0e0c0e0f0aaf0aaf0aaf0aafcf8fcf8fcf8fcf8faf0faf0aa00aa00a200a200a200a200,0xdd00dd00cc00cc0d0d0d0d0c0c0c0c0faf0faf00aa00aaf0faf0fa00aa00aa30ba30ba30ba30ba00a200a200a200a2c0eac0eac0eac0eaf0faf0faf0f0f0f0,0xffc0ffc0c0c0c0c0ffc0ffc000000000aa80aa80aa80aa80aa88aa88ffccffcca8a8a8a8fcfcfcfc50f050f000f000f0eecceeccffccffcc0f050f050f000f00,0xff0cff0c00000000fc00fc00ff00ff00a8a8a8a8aaaaaaaa02020202aaaaaaaafcfffcff000000000003000300000000fdfdfdfd000000005757575700000000,0x30f030f00000000020a020a020a020af2faf2faf2faf2faffcfffcfff00ff00ff30ff30ff00ff0000cf00cf000000008aaa8aaa8aaa8aaa08aa08aa08aa08aa,0xaa88aa88aaaaaaaaffcfffcfffccffccaa8aaa8aaa8aaa8af0c0f0c0000000005577557700000000cf0fcf0fcc00cc00fcf0fcf0cc00cc00cf0fcf0f00000000,0x3f0f3f0f33003300f3f0f3f033003300f3f0f3f0f0f0f0f03f0f3f0f000000000c0f0c0f000000000a8a0a8a0a8a0a8af0fcf0fc00000000f0c0f0c0f0f0f0f0,0xaaa0aaaaaaaaaaa0222022202220222a888a888a888a88830f030f000f000f00f030f030f000f0000f300f300f000f0ff88ff88ffaaffaaf8f8f8f8fafafafa,0x3303330333003300ffc0ffc0ffccffccffa0ffa0ffaaffaaececececeeeeeeee0202020222222222eceeeceeeceeecee2202220222022202fcccfccccccccccc,0xfcccfcccfcfcfcfc3033303330303030faf0faf0fafafafaeecceecceeeeeeee0022002222222222aa88aa8888888888f0faf0fafafafafacceecceeeeeeeeee,0xc000c000c000c0c000c000c000c000c4c4c4c4c4c4c4c4a000a000a000a0000088008800880088880088008800880008080808080808088080808080808080,0xf000f000f0f0f0f0f0fff0fff0f0f0f0f000f00000000000cc00cc00ff00ff00f3f3f3f3f0f0f0f030003000300030000c000c000c000c00]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 63 64 65 0xfff s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x5132398025c24c85731ac820d285f8359032202c4b2190262030c0638731119]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x1409802198320106170a8240500c088f]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 0 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 0 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 5:=lowSearch s0_B s0_l_4 (by decide+kernel)

def s1_T:Nat:=0xacacacacacacacac
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[2,3,5,7],[0,1,4,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[4,8,32,0x80]
def s1_QM:List Nat:=[1,2,16,64]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 15 16 0x1111 0xffff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [63]
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nx:=[]) (s1h 0 0 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 3:=lowSearch s1_B s1_l_2 (by decide+kernel)

def s2_T:Nat:=0x6666666666666666
def s2_R:List Nat:=[0,1]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2],[0,3])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4]
def s2_QM:List Nat:=[1,8]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 3 4 5 15 s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in2 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [31]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x1ac01ac01ac01ac
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x3333333333333333,5,[0,2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff,3,[0,1,2],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0x3333333333333333,5,[0,2,3],false),(0xff00ff00ff00ff,3,[0,1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
def s3_C:=uC [0xe10540220640441c808829011012020080080008]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32,0x80,0x100]
def s3_QM:List Nat:=[1,2,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 8 0x7ff 0x800 0x100200400801 0x7fffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (9,4) else (5,4)) else (65537,3)) else (bif bt v 2 then (8,3) else (4,3))) else (bif bt v 1 then (65544,2) else (65541,2)))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 2 [0x7140a70a3e]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 8 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 7 [0x4c9c45e843c74c9c5009ca3780010a3f1]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 3 8 [0x1f6]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 7 [0x380052742650e21249cb600133]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 13 8 [0x7b9402c87643a]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 5 [0xc0003e08dd61d1f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 8 8 [0xf4ba84]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 3 8 [58]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x18fa18fa18fa18fa
def s4_R:List Nat:=[0,1,2,3]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[1,3,4,5,6,7,11,12],[0,2,8,9,10,13,14,15])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,8,16,32,64,0x80,0x800,0x1000]
def s4_QM:List Nat:=[1,4,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in4 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_5:=s4s 1 [0x7f]
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 6:=lowSearch s4_B s4_l_5 (by decide+kernel)

def s5_T:Nat:=0xbcbcbcbcbcbcbcbc
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s2_B s2_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[2,3,4,5,7],[0,1,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,16,32,0x80]
def s5_QM:List Nat:=[1,2,64]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 7 8 0x1249 0x7fff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [63]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 4:=lowSearch s5_B s5_l_3 (by decide+kernel)

def s6_T:Nat:=0x2e2e2e2e2e2e2e2e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
def s6_Z:List SliceD:=[]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=fun _ h=>by cases h
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,2,3,5],[0,4,6,7])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide+kernel)
def s6_PM:List Nat:=[2,4,8,32]
def s6_QM:List Nat:=[1,16,64,0x80]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 0 15 16 0x1111 0xffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_2:=s6s 1 [63]
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 0 0 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 3:=lowSearch s6_B s6_l_2 (by decide+kernel)

def s7_T:Nat:=0x1ada1ada1ada1ada
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s7_B s2_B s2_L (by decide+kernel)
theorem s7_s_1:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[3,0,1],true):=mkSlice (w:=4) s7_B s1_B s1_L (by decide+kernel)
theorem s7_s_2:SliceProp true s7_R s7_T (0xff00ff00ff00ff,4,[1,0,2],false):=mkSlice (w:=0) s7_B s5_B s5_L (by decide+kernel)
theorem s7_s_3:SliceProp true s7_R s7_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s7_B s6_B s6_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x3300330033003300,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,0,1],true),(0xff00ff00ff00ff,4,[1,0,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s7_s_0
 · exact s7_s_1
 · exact s7_s_2
 · exact s7_s_3
def s7_C:=uC [0x60080080004]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,16,64,0x80,0x200,0x800,0x1000]
def s7_QM:List Nat:=[1,4,32,0x100,0x400,0x2000,0x4000,0x8000]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 4 0xff 0x100 0x101010101010101 0xffffffffffffffff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 3 [0x50db2151f]
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl (by decide+kernel)
def s7_x_4:=toC256 s7_d_4
def s7_d_5:=s7s 1 [0x7f]
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nx:=s7_x_4) (s7h 2 4 [1]) s7_cfg s7_l_4 rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 6:=lowSearch s7_B s7_l_5 (by decide+kernel)

def s8_T:Nat:=0x1e1e1e1e1e1e1e1e
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s8_B s2_B s2_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[1,2,3,4],[0,5,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,4,8,16]
def s8_QM:List Nat:=[1,32,64,0x80]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 15 16 0x1111 0xffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [63]
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 4:=lowSearch s8_B s8_l_3 (by decide+kernel)

def s9_T:Nat:=0x1a1a1a1a1a1a1a1a
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s9_B s2_B s2_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[1,3,4],[0,2,5,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,8,16]
def s9_QM:List Nat:=[1,4,32,64,0x80]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 31 32 0x421 0x7fff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [63]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 4:=lowSearch s9_B s9_l_3 (by decide+kernel)

def s10_T:Nat:=0x35a035a035a035a
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xcc00cc00cc00cc,3,[0,2],false):=mkSlice (w:=2) s10_B s2_B s2_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s10_B s8_B s8_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2],false),(0x5555555555555555,4,[2,1,3],false),(0x3333333333333333,4,[0,3,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16,64,0x100,0x200]
def s10_QM:List Nat:=[1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 4) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 6:=lowSearch s10_B s10_l_5 (by decide+kernel)

def s11_T:Nat:=0x1acbbbc01acbbbc
def s11_R:List Nat:=[0,1,2,3,4]
def s11_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0x55005500550055,4,[1,4,2],false):=mkSlice (w:=0) s11_B s9_B s9_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0x5500000055,3,[1,2],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_3:SliceProp true s11_R s11_T (0xf000f000f000f00,3,[4,1,0],true):=mkSlice (w:=8) s11_B s1_B s1_L (by decide+kernel)
theorem s11_s_4:SliceProp true s11_R s11_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_5:SliceProp true s11_R s11_T (0x2222222222222222,3,[2,3,4],false):=mkSlice (w:=1) s11_B s6_B s6_L (by decide+kernel)
theorem s11_s_6:SliceProp true s11_R s11_T (0x3333000033330000,5,[0,2,3],false):=mkSlice (w:=16) s11_B s0_B s0_L (by decide+kernel)
theorem s11_s_7:SliceProp true s11_R s11_T (0x50500000505,3,[1,3],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_8:SliceProp true s11_R s11_T (0xf0f00000f0f,4,[0,1,3],false):=mkSlice (w:=0) s11_B s5_B s5_L (by decide+kernel)
theorem s11_s_9:SliceProp true s11_R s11_T (0xa0a0a0a0a0a0a0a,3,[1,3,4],false):=mkSlice (w:=1) s11_B s6_B s6_L (by decide+kernel)
theorem s11_s_10:SliceProp true s11_R s11_T (0x1111111111111111,3,[3,2,4],false):=mkSlice (w:=0) s11_B s6_B s6_L (by decide+kernel)
theorem s11_s_11:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,6,[1,0,3,4],false):=mkSlice (w:=0) s11_B s7_B s7_L (by decide+kernel)
theorem s11_s_12:SliceProp true s11_R s11_T (0x5555555555555555,6,[3,4,1,2],false):=mkSlice (w:=0) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_13:SliceProp true s11_R s11_T (0x3333333333333333,6,[2,0,3,4],false):=mkSlice (w:=0) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_14:SliceProp true s11_R s11_T (0x555500005555,4,[2,3,1],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
theorem s11_s_15:SliceProp true s11_R s11_T (0xffff0000ffff0000,7,[0,1,2,3],false):=mkSlice (w:=16) s11_B s3_B s3_L (by decide+kernel)
theorem s11_s_16:SliceProp true s11_R s11_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s11_B s1_B s1_L (by decide+kernel)
def s11_Z:List SliceD:=[(0x505000005050000,3,[1,3],false),(0x55005500550055,4,[1,4,2],false),(0x5500000055,3,[1,2],false),(0xf000f000f000f00,3,[4,1,0],true),(0xff000000ff,4,[0,1,2],false),(0x2222222222222222,3,[2,3,4],false),(0x3333000033330000,5,[0,2,3],false),(0x50500000505,3,[1,3],false),(0xf0f00000f0f,4,[0,1,3],false),(0xa0a0a0a0a0a0a0a,3,[1,3,4],false),(0x1111111111111111,3,[3,2,4],false),(0xf0f0f0f0f0f0f0f,6,[1,0,3,4],false),(0x5555555555555555,6,[3,4,1,2],false),(0x3333333333333333,6,[2,0,3,4],false),(0x555500005555,4,[2,3,1],false),(0xffff0000ffff0000,7,[0,1,2,3],false),(0xff000000ff0000,3,[0,1,2],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
 · exact s11_s_3
 · exact s11_s_4
 · exact s11_s_5
 · exact s11_s_6
 · exact s11_s_7
 · exact s11_s_8
 · exact s11_s_9
 · exact s11_s_10
 · exact s11_s_11
 · exact s11_s_12
 · exact s11_s_13
 · exact s11_s_14
 · exact s11_s_15
 · exact s11_s_16
def s11_C:=uC [0x644415078c8082a0f00c10540c31220a83c604879418c4882b0f18321e32420a83c41487886841a0618b21e2004344088308310608220c20241820c8300f02020e4184008588190608120c206434624878090c4a0f10221a01c20a81840c8588390b01c2024344148300c0160280480800e01802804006008008002e,0x50632220ac3c238405030c98c9082b0f19018910561e11a200818648624415878c9882a0f07]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[2,3,4,5,7,8,9,11,12,13,15,18,19,21,23,24],[0,1,6,10,14,16,17,20,22,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,16,32,0x80,0x100,0x200,0x800,0x1000,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000]
def s11_QM:List Nat:=[1,2,64,0x400,0x4000,0x10000,0x20000,0x100000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s11_C16:=toC16 s11_t.cuts
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (bif bt v 10 then (1039,11) else (1007,11))) else (bif bt v 9 then (bif bt v 10 then (952,11) else (216,11)) else (bif bt v 10 then (191,11) else (190,11)))) else (bif bt v 8 then (bif bt v 9 then (873,10) else (691,10)) else (bif bt v 9 then (687,10) else (323,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (203,10) else (184,10)) else (bif bt v 9 then (171,10) else (153,10))) else (bif bt v 8 then (bif bt v 9 then (152,10) else (151,10)) else (bif bt v 9 then (150,10) else (148,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (130,10) else (120,10)) else (bif bt v 9 then (114,10) else (112,10))) else (bif bt v 8 then (bif bt v 9 then (106,10) else (97,10)) else (bif bt v 9 then (91,10) else (85,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (62,10) else (58,10)) else (bif bt v 9 then (36,10) else (34,10))) else (bif bt v 8 then (bif bt v 9 then (30,10) else (28,10)) else (872,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (77,9) else (64,9)) else (bif bt v 8 then (40,9) else (32,9))) else (bif bt v 7 then (bif bt v 8 then (26,9) else (25,9)) else (bif bt v 8 then (24,9) else (23,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (21,9) else (15,9)) else (357,8)) else (bif bt v 7 then (310,8) else (87,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (78,8) else (60,8)) else (bif bt v 7 then (27,8) else (22,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (19,8)) else (18,7))) else (bif bt v 5 then (bif bt v 6 then (17,7) else (16,7)) else (bif bt v 6 then (12,7) else (4,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (1,7) else (0,7)) else (14,6)) else (bif bt v 5 then (13,6) else (11,6))) else (bif bt v 4 then (bif bt v 5 then (8,6) else (2,6)) else (10,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (7,5)) else (bif bt v 4 then (6,5) else (3,5))) else (bif bt v 3 then (65544,4) else (65541,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (5,4)) else (65543,3)) else (bif bt v 2 then (65542,3) else (65536,3))))
def s11s:=Packed.states g_in5 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 7 [0x35b5815219228f25380401ada4d9f0142a4325904684cc405c091882147d1]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 53 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
def s11_x_3:=toC256 s11_d_3
abbrev s11L4:=LevelN true s11_T 4
theorem s11g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 3 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_3 Wp hs=true):s11L4 Wp:=levelStep_fast (nx:=s11_x_3) hs s11_cfg s11_l_3 rfl h
def s11d4_0:=s11s 32 [0xd21688214b886b9c456f0124f9f1186131147c54c4cc21b0a51411a7c1a1ce79aca8bfa079a6af039d92879981673e625a21ce93ba4a2e2aaa389eb2a507316500aee93ec409bd08e43082a89846b818c3510420a28f810db6279698c04c387d4208c2ba9f18800a569439e626a25295bc0493a7e3]
set_option maxHeartbeats 0 in
theorem s11l4_0:s11L4 s11d4_0:=s11g4 (s11h 3 53 [0xe66]) (by decide+kernel)
def s11d4_1:=s11s 32 [0x40567808744f2710d81410f98ba5a2ed06cd9557915c03465616846a49a0c3e13003eaca879a6a118498a8078d0fa28a1f543a7a2d18757b25c555403b343e0e363a16aaf20f9c31c034987c546bc88c4523a1361ae8e491e7c83e621ae4b167a0f249e711591880047d3]
set_option maxHeartbeats 0 in
theorem s11l4_1:s11L4 s11d4_1:=s11g4 (s11h 2 53 [30]) (by decide+kernel)
def s11d4_2:=s11s 32 [0x4b42f09b989c4009e9c3e071b514c6211c1870c038a27eaa820b9147cc446455823c2822710abfcc54a11830e300e50d32d43cd8085280364c3e310851410f84a466d3c133706afac4a11014a37808744f90c4cc4054348cdc13358af050809f908e89a62666a82142027f1]
set_option maxHeartbeats 0 in
theorem s11l4_2:s11L4 s11d4_2:=s11g4 (s11h 3 54 [0xdfffe]) (by decide+kernel)
def s11d4_3:=s11s 32 [0xb022984a30c561d3586bacc42eda0ce8f066271c9c11ae0a242e054b871c9ce84235c0c11c8ee62a186388846b819e3800266e0af02390846b418ad0628572229aca90e8a4b10c0860e4e1100436904db621955041158ce1411a7cd]
set_option maxHeartbeats 0 in
theorem s11l4_3:s11L4 s11d4_3:=s11g4 (s11h 4 55 [0x2de03d6f]) (by decide+kernel)
def s11d4_4:=s11s 32 [0x118498a80785a67e0a6c21198863548d45043e6251218a874f149cc225146a3831464cf94928a72326d48798a5c426c48d391b74d42cc236294e293535fd09690fa6e12d41f3887d4dd08156ad9425a84e19d100086bcf8c6504387c4618a1d498fbb0605b135f625282147e5]
set_option maxHeartbeats 0 in
theorem s11l4_4:s11L4 s11d4_4:=s11g4 (s11h 3 53 [0x36ded]) (by decide+kernel)
def s11d4_5:=s11s 17 [0xf24e00152192b1a9c192983d0a90c9087e06b16366900589d07c161c52aa19615074d6c6559140054b813c94e2192d0049b6415232ae143242362b06568998a087cd]
set_option maxHeartbeats 0 in
theorem s11l4_5:s11L4 s11d4_5:=s11g4 (s11h 10 55 [0x67cc404859f911e019]) (by decide+kernel)
def s11_d_4:=((s11d4_0++(s11d4_1++s11d4_2))++(s11d4_3++(s11d4_4++s11d4_5)))
theorem s11_l_4:s11L4 s11_d_4:=(LA (LA s11l4_0 (LA s11l4_1 s11l4_2)) (LA s11l4_3 (LA s11l4_4 s11l4_5)))
def s11_x_4:=toC256 s11_d_4
abbrev s11L5:=LevelN true s11_T 5
theorem s11g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 4 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_4 Wp hs=true):s11L5 Wp:=levelStep_fast (nx:=s11_x_4) hs s11_cfg s11_l_4 rfl h
def s11d5_0:=s11s 32 [0x8b55372457800a569c39d163c770549b3249d8838cac12c56600c36a14a9e8830ae414c0eb3e6a3725d9c61230c8f99a4e95e252d58268c42d6f013002c366252611dae0bd59c0048a3738c24b8c1f330a7428d4f4a2d9e00157147f5]
set_option maxHeartbeats 0 in
theorem s11l5_0:s11L5 s11d5_0:=s11g5 (s11h 18 53 [0x62b00888c0640445b9bcc366]) (by decide+kernel)
def s11d5_1:=s11s 32 [0x2ad7924eb7bb6071558060acab308d70339338e4e30e8c31540041559bb0a6810e5e200c1c3e56084151d9265600105e9f91926560010529fa33cb4ec39d86c609999c6124f331a0012ebc41187513ee460c7e9525b800417a7e7]
set_option maxHeartbeats 0 in
theorem s11l5_1:s11L5 s11d5_1:=s11g5 (s11h 28 57 [0x1845dfcfb3edc429c6d2dcdccd016e6667f9bb3]) (by decide+kernel)
def s11d5_2:=s11s 32 [0x12d88ec2f4c6162414a51ea168a840aab56b229dac61266c57217ae05284eae91061d54f9c852ac45e20c04e9f1c800a569c39ca2ddd4c3f10516b0a52bc45a65601b51046ece583007665643ecdc6d9279985880c5409b1ec918d07f9]
set_option maxHeartbeats 0 in
theorem s11l5_2:s11L5 s11d5_2:=s11g5 (s11h 7 65 [0x70c6c301e]) (by decide+kernel)
def s11d5_3:=s11s 32 [0x1e9b04f5971556141b4e28c0024471f3513d4e94197a122f5983b800910bd3e9d5dc3f0014ab3848873a3ab81b1848a6e58555017aaf091a48dd53007a666b2aa11a19c920a148c2c547ccd64c84255a3b006161f330c541051ec418147ce762c7b]
set_option maxHeartbeats 0 in
theorem s11l5_3:s11L5 s11d5_3:=s11g5 (s11h 20 66 [0x2dc0447847a0223c3da3cd01ea1b7b16e]) (by decide+kernel)
def s11d5_4:=s11s 32 [0xc619d1054f4918147ce43153d246071f39089798a017a7c56002358f086f780029451f2d3cd4b8bfa079adc59d6a79a5f0e71675eacb85e79acb8799e61ce6059cf8d40052b4e1ce51e8dc4a4c2d65a214a97d00eb4ecf4d04f45553fa07b413b08d5000c1227d7]
set_option maxHeartbeats 0 in
theorem s11l5_4:s11L5 s11d5_4:=s11g5 (s11h 24 71 [0x1cf918366f76ef7db88db968433203c35101e11e]) (by decide+kernel)
def s11d5_5:=s11s 32 [0x3c001c2cebc003ae28f969ec96ba3d003aab8f93d04ec00665dd0a5001cdabe77826283d75c8dc04c507cd451f474c120226e00536a7109063a371813d548c503153e7211a818315011a420a2f8608750235818c2b6484151d981411a7dd]
set_option maxHeartbeats 0 in
theorem s11l5_5:s11L5 s11d5_5:=s11g5 (s11h 20 63 [0xc5d8b9701403170140335ffb7009e004f156f7e]) (by decide+kernel)
def s11d5_6:=s11s 32 [0x2c6cf4302ae437249e3d929070f958224f476c0e2958672671a0139d1b70a707486e20835d39809070f95823d86bb24dc6e53b38c24c959894b560a434693e57885ade02907d9a4f87e02c3662532176eb21f0d72dce3092e907f3]
set_option maxHeartbeats 0 in
theorem s11l5_6:s11L5 s11d5_6:=s11g5 (s11h 30 81 [0x43c86407846be4b11cb7b17eb780b3700f3405b99a9f6]) (by decide+kernel)
def s11d5_7:=s11s 32 [0x6895c12e087ccda23a01733504d261f1d7f216213abd688c4021f24ad8657452890e60004dc83e725b29f0c55e864f925d8a20d71c9ebaea77a242f22093d1d920a166620f3d3cc858a8f99885994760162b3152179101ae804eb68ec96e907db]
set_option maxHeartbeats 0 in
theorem s11l5_7:s11L5 s11d5_7:=s11g5 (s11h 26 89 [0x733ffe6f0be03581eb11b4be36912181e2101e01e]) (by decide+kernel)
def s11d5_8:=s11s 32 [0x3417fb2ce006ed5a90fb372e65ca4506c47724f3089be86055aea49ceeee7184865d438c24b9a1f1704291a9660859ce3094c50e3092e0973e6a71093447c33d6e6c283f23d82a0d9922dc02e387e7]
set_option maxHeartbeats 0 in
theorem s11l5_8:s11L5 s11d5_8:=s11g5 (s11h 10 95 [0x795fe611e66e]) (by decide+kernel)
def s11d5_9:=s11s 32 [0x1f54042fb447572ea01a0a3e1d19735d7522d73ed566c1fd4a5c1101f33007ba9bfa268b11f245b68dc42ed47ccc0148a3710b821f198a0bf5d401b2a2905fa37007b6abb427c01e8ae3e4e2aa32e8af60d09f5c2aaa9c65cc00245a1f0b96608b4b8f89c0344c7d7]
set_option maxHeartbeats 0 in
theorem s11l5_9:s11L5 s11d5_9:=s11g5 (s11h 14 98 [0x2ddd011101e011111941e]) (by decide+kernel)
def s11d5_10:=s11s 32 [0x1bd149d75f07d76a3df3e6af170faaae003cd1b8cbb1a3023581973001a32f0822376810e95c00d9ab508d6065cc0068ab92848dd7684ea01a29724312cc235c0cd2e19769e802e687e55e0084c0461266a01e2e149d28fa9f]
set_option maxHeartbeats 0 in
theorem s11l5_10:s11L5 s11d5_10:=s11g5 (s11h 26 103 [0x661b7d7e07c78dfe1909c4202c2232032224263d2de]) (by decide+kernel)
def s11d5_11:=s11s 32 [0x10160e8b6659821e023e4e2669d1012f4b2da2940ab2b510160e8adafcaf011e3e3508d60665c230636629400736b4ac237042820cfb57610fc012b823e4fe9162764388493b000847cf99ba68dd15b2557d]
set_option maxHeartbeats 0 in
theorem s11l5_11:s11L5 s11d5_11:=s11g5 (s11h 21 114 [0x84c798c580444bcb0088b659adfe7ffd]) (by decide+kernel)
def s11d5_12:=s11s 32 [0x428a3e252336099880b1e3669a12d1331d161e466c13361d5f58942d3bf1880b04a567043a2a8c8cd8266c6880adaf010a3e4a466420242663a287cb119b1fe94e13aad9453919a9e099b2e9429b84cb0e30919e029c7e7]
set_option maxHeartbeats 0 in
theorem s11l5_12:s11L5 s11d5_12:=s11g5 (s11h 59 118 [0x1c0222a2562b2080d3ec3988a0b8b487363157ccbbf034ff5b3ced4ff672c0b088090f3bfd2c02562b53ec5e5b9e76]) (by decide+kernel)
def s11d5_13:=s11s 32 [0x7675dba14bc805cc3ce637210f7b05203ce623d0081abf49d90e2760012e6f013e764c47a11ac0ccb8a60e6410f9abb29024ad46ec8b1c3e4e4b283728ec6091bb208c022ddac7c0f32087c6a11ac3845001810a7e7]
set_option maxHeartbeats 0 in
theorem s11l5_13:s11L5 s11d5_13:=s11g5 (s11h 16 129 [0x1807bdf6ebec02d6ef7f806dfe]) (by decide+kernel)
def s11d5_14:=s11s 32 [0x1f083f08d0018d8dd8f0a6ca00d9d939e14ba8236746efca00f36aafe4f411e987d95f3bbb80041a67c9d32022935e92d8fd29d3710b3acbbb496e1e70a61f6a94e3ff48b13b2dc6ed6a70eef0142987cd5e00141b27f9]
set_option maxHeartbeats 0 in
theorem s11l5_14:s11L5 s11d5_14:=s11g5 (s11h 28 133 [0x242c62cde631ea0ebecc3d66f407befb79b32d6]) (by decide+kernel)
def s11d5_15:=s11s 32 [0x443591e8460c53c00a634227c5204e93af8e004fc11f17199089b85c8a4f401b4a6e13a9e80041727ccd684f5500b423d0810eaac6ccf35a95e979ed0b6803e145e4862ab08c247851f5aeda1f8440cafd2802c54e20f0a3eb5dac2cf8fcf687d]
set_option maxHeartbeats 0 in
theorem s11l5_15:s11L5 s11d5_15:=s11g5 (s11h 20 66 [0x480023c011c008d198120008f0047002340118008c00458022c0114198a03686e]) (by decide+kernel)
def s11d5_16:=s11s 32 [0x21b5987c72282354e80acda8c1cc4f7d1067ac4dd020836d47730c0833c25cf9a8c1a7a0833c51f353e31694ec88c88d433d37d4412a113b5480057537d0430612e9e9f184aa3b00ed5a314876f09d43d08e0c5c601e50429b1f357770008884f93d636b7d]
set_option maxHeartbeats 0 in
theorem s11l5_16:s11L5 s11d5_16:=s11g5 (s11h 12 140 [0x375bb3f373717e]) (by decide+kernel)
def s11d5_17:=s11s 32 [0x44742f497c3f11114ba8208f46e00445b577d989e804b14dce1bc97662f5dec3bc8fc11dcb7c52f5ddc3ba87731f842dc011c8a3ed5dc47e710911ca1694770447330fb519b1f8da8a4f401dcdbe627ab13b1013adc9c4249d800436a7f3]
set_option maxHeartbeats 0 in
theorem s11l5_17:s11L5 s11d5_17:=s11g5 (s11h 11 145 [0xc039974effd806ade]) (by decide+kernel)
def s11d5_18:=s11s 32 [0x9e97c9141abde347ef165b89eb2e2aac28304900091387c4e1d66b89e82987c74dc4825f42f5e243f09714ba8257546e0024425cfb5702450118ca7a62e71178015f987cd52d562370c96cbc0c925567448c4457af0e3f78514bd4b31fbc184eaf5e043bfbf]
set_option maxHeartbeats 0 in
theorem s11l5_18:s11L5 s11d5_18:=s11g5 (s11h 18 57 [0x2dd980920c02286011001241993f335bd6]) (by decide+kernel)
def s11d5_19:=s11s 32 [0x5240991bce18139d62129c8bc402147c6a11ac0ccb8a5001d30fb54b70fc014ab4e7b2b72e34ec011db4f496f40bb0131673897800452a7c9e715e008ec11f27d09e82142d67cd4c66627a492f0009672e1988f4018d823e4e1322aa9789e9c5f]
set_option maxHeartbeats 0 in
theorem s11l5_19:s11L5 s11d5_19:=s11g5 (s11h 12 146 [0x1ff379acfb366dde]) (by decide+kernel)
def s11d5_20:=s11s 32 [0x1957047193846b1e0a7240041d339c64e6ac036611ac0c099b38938222f0c314d883b00026d528d3d08d60604ceca4f404e55ac1b508c18295c806d422810c1c7ce47ece22f0429b5d0591e9c64e39c152087f3]
set_option maxHeartbeats 0 in
theorem s11l5_20:s11L5 s11d5_20:=s11g5 (s11h 11 149 [0x15a7e431f9796601e6]) (by decide+kernel)
def s11d5_21:=s11s 32 [0x126d5d863b17809d28b39b50c5680142bb108d60665c22e6287659a8a6b2e43ad98de8060235421a198b801f9604342299846b400339594ad4e3939d2846810c762436c0f356a216d0009b5e20870a3e6a4363b80041367f3]
set_option maxHeartbeats 0 in
theorem s11l5_21:s11L5 s11d5_21:=s11g5 (s11h 59 147 [0x5c0a511f8cac5c0a411f814600a20050802803013e009e15a1702745be042f5235fce7f3ae473b01380b8136009c004d862f5a7ed1f97026827f1f813418bfd7db3f2ff5f6cfddf3fe]) (by decide+kernel)
def s11d5_22:=s11s 32 [0x19c99c7270c6c600a1d59890b02a58532c29761c64e625cb128d8306da862b0a15b131d6d5f00046b8faaf750ce54485a00152d94104cb1e0054a66a71a013972be007c410a087f5]
set_option maxHeartbeats 0 in
theorem s11l5_22:s11L5 s11d5_22:=s11g5 (s11h 67 166 [0x561f9ccdd6f6e9b7dbf8bb2701ef2762f6fe64fdb8c507448c2f225d3f96e0908465bdb8bb8c8d7e9ede62c5db8c5b8c664ec712fd96]) (by decide+kernel)
def s11d5_23:=s11s 32 [0xe0d9a5eb4e3eed9a5db4e302d99afa80252b270d2925c235c0c09c394cb0a5d92981327149c235c0d3963803023735004e387c9cdcd1b846b819c9890b4002a5d1ca56671c9c11d1891b67b997d0a00156ad4302187d3]
set_option maxHeartbeats 0 in
theorem s11l5_23:s11L5 s11d5_23:=s11g5 (s11h 31 185 [0x33ec1cd5edf9168c50546bd101e1270a4aebf210078842318a46623d16be]) (by decide+kernel)
def s11d5_24:=s11s 32 [0x2974f487d9b8133a1325eac5d7404572b0f50415610f8e487d44b74e3e3dc24425a97ac69c2357a0c4a70559f5a25a3f9da13d0425a8bc94a9c7c9f4083a3d9d413582d0cd494e547c9ce21215946e6bad9a5fb0f955a85db9c0006049d3]
set_option maxHeartbeats 0 in
theorem s11l5_24:s11L5 s11d5_24:=s11g5 (s11h 23 175 [0x18000c2006000304018400c113fc7f817a00c013fc7fb017a399abe2156605e0e]) (by decide+kernel)
def s11d5_25:=s11s 32 [0xfa53d18131f48152a07cccf9d6ef22bb5a72be91c59c26484b4e25e4848d3bdc5f08b1370a9478f5e90fa3dddc8113d2915d49062b7243e9bb423e113d1b15d4904daf2157a13d246be8bf72c52e43ecdc6d8208b0f99e82997d]
set_option maxHeartbeats 0 in
theorem s11l5_25:s11L5 s11d5_25:=s11g5 (s11h 8 195 [0xaf90495f2092be41201e]) (by decide+kernel)
def s11d5_26:=s11s 32 [0x2d7421f687a21e4d9729121b1589b8a16d4f44d50616023b08d6066542145000a5a93e6a146111b8a2c50f9ad21dd4dc213f68facb1f0f5a91dc00a6d6911ba3708ad865745307044c7ce6927a0076c51f2dec3629bd01bb476087dd304f999ba98faddc3753e97d]
set_option maxHeartbeats 0 in
theorem s11l5_26:s11L5 s11d5_26:=s11g5 (s11h 7 150 [0x57eac2e9fc7f2d]) (by decide+kernel)
def s11d5_27:=s11s 32 [0x7800fbdb57974f4b046b3a2c22914b42f56bc3e3f6113b4c52e8a5aac5fa4fa618f4de56eb129f5ad5dad5ac4dcddcbd11a0314fb91fd02479e9b883df4ef526e002a561f271231ec4054b5af2a9e8629840a2853e73490c85626e7dabd19d09d5d]
set_option maxHeartbeats 0 in
theorem s11l5_27:s11L5 s11d5_27:=s11g5 (s11h 7 196 [0x18bb3104b54e]) (by decide+kernel)
def s11d5_28:=s11s 32 [0x48d34204090e1f943231ebc002842cf9c862a76326b5800f36cde0014dc843d84d8a4f46dd0ded6e11a9708830ee16e8fc11214f36cd42cc235971b742e52dc23061e6002cd751498e8e2d9ad8a3ccbd]
set_option maxHeartbeats 0 in
theorem s11l5_28:s11L5 s11d5_28:=s11g5 (s11h 23 197 [0x86e462213108088b6923ed7f3f18088808088cb17]) (by decide+kernel)
def s11d5_29:=s11s 32 [0x62f840844ecc8c527a10be29a9d21d149e846a061f940dea3e11ac0c3821f3a5121a2514f430c5747044f4317450fa1184a13350d76726fada40173bb108c24216ce40173ab50c5672326da40079bb108c24394001362167f9]
set_option maxHeartbeats 0 in
theorem s11l5_29:s11L5 s11d5_29:=s11g5 (s11h 30 91 [0x4e0026c0d80cc0c0650026827f1f81981a5f61fffb77ed2ff7e0648032017f2f819419edc3]) (by decide+kernel)
def s11d5_30:=s11s 32 [0xc318e8079d66a11ac0cf1813349a0041db2bc08c5a00235ca8461256af077dd2969aaa00d859a8ef846b000b4d808d5067a832ba196119c8023566a11ac0cce920c567211ac0c102c7400aeb3508108ce4333a48a159cadbaba016d451f3508108d5f]
set_option maxHeartbeats 0 in
theorem s11l5_30:s11L5 s11d5_30:=s11g5 (s11h 36 205 [0x18c6519c016939a4d3004c4448421ee9933aa6a8d0111312f2cbe7bb09cc26b8f8b97]) (by decide+kernel)
def s11d5_31:=s11s 32 [0x6b68b02bd2d34ebf52355eadba756d56a6ba9e85db3831e84333bc13d35b6b53258f3ecd42a4655c2bf8864a8024db351216054b5a20ec195604cb6a11ac0cae8460da8f0a6e4742a56d2420eda9448a7d]
set_option maxHeartbeats 0 in
theorem s11l5_31:s11L5 s11d5_31:=s11g5 (s11h 39 206 [0x353ffd8ec3d00df07e01bc35d04181ba17f81b800da006e8036401b800db09dbcb81b400d7006c8afd7fa48bfc0d709e288ca601ac284bc3]) (by decide+kernel)
def s11d5_32:=s11s 32 [0x174add2fd0f953d0bb5066df047615232ad1c0064843e6611a42468626191f119089d8647401eeb6a186cd0c4c3e0160d2f08d47ba193d0a96b441d400a45b508d2d04ff00c30f9b1191d8420c9f2450e9d8fba0c08a7d]
set_option maxHeartbeats 0 in
theorem s11l5_32:s11L5 s11d5_32:=s11g5 (s11h 18 183 [0xe20bfedc0e2006b8ac0e103af5403583ff2e070099174e9]) (by decide+kernel)
def s11d5_33:=s11s 26 [0x1813e94f5fc864a61a35684f5e700cdd7380d7a3d587618faae19ba35ebd31f47a34dd6ecc70a960cf258b1ad99bfb4615263800c937f3e4e302bb5b9089b86d862a7a536111f1230ad7d]
set_option maxHeartbeats 0 in
theorem s11l5_33:s11L5 s11d5_33:=s11g5 (s11h 30 227 [0x75a442ed6c25daa66b976aa96e022323d235e776e225ae4404e4e]) (by decide+kernel)
def s11_d_5:=(((((s11d5_0++s11d5_1)++(s11d5_2++s11d5_3))++((s11d5_4++s11d5_5)++(s11d5_6++s11d5_7)))++(((s11d5_8++s11d5_9)++(s11d5_10++s11d5_11))++((s11d5_12++s11d5_13)++(s11d5_14++(s11d5_15++s11d5_16)))))++((((s11d5_17++s11d5_18)++(s11d5_19++s11d5_20))++((s11d5_21++s11d5_22)++(s11d5_23++s11d5_24)))++(((s11d5_25++s11d5_26)++(s11d5_27++s11d5_28))++((s11d5_29++s11d5_30)++(s11d5_31++(s11d5_32++s11d5_33))))))
theorem s11_l_5:s11L5 s11_d_5:=(LA (LA (LA (LA (LA s11l5_0 s11l5_1) (LA s11l5_2 s11l5_3)) (LA (LA s11l5_4 s11l5_5) (LA s11l5_6 s11l5_7))) (LA (LA (LA s11l5_8 s11l5_9) (LA s11l5_10 s11l5_11)) (LA (LA s11l5_12 s11l5_13) (LA s11l5_14 (LA s11l5_15 s11l5_16))))) (LA (LA (LA (LA s11l5_17 s11l5_18) (LA s11l5_19 s11l5_20)) (LA (LA s11l5_21 s11l5_22) (LA s11l5_23 s11l5_24))) (LA (LA (LA s11l5_25 s11l5_26) (LA s11l5_27 s11l5_28)) (LA (LA s11l5_29 s11l5_30) (LA s11l5_31 (LA s11l5_32 s11l5_33))))))
def s11_x_5:=toC256 s11_d_5
abbrev s11L6:=LevelN true s11_T 6
theorem s11g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 5 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_5 Wp hs=true):s11L6 Wp:=levelStep_fast (nx:=s11_x_5) hs s11_cfg s11_l_5 rfl h
def s11d6_0:=s11s 32 [0x598201376ea6181180973e7b582f52f3012abb1431ff40bd45e00c303acb710dd8264d9842a3ef78bfb0bb684f8030bbae0bd40911f87596e21bb04b8c1f33780220a3ef5c0014e851a3f1577728b1f8015777]
set_option maxHeartbeats 0 in
theorem s11l6_0:s11L6 s11d6_0:=s11g6 (s11h 95 53 [0x3dfbbd3d21e6cf5b9aa3ef47d6190bbc0b17a43dcfa8c90bbc6ccd2f4b3b678cbcfcb4b30c05dd9f3913ecd86d2f3747567e59398b00a0a6d8d380f369f9b11e6b69db9]) (by decide+kernel)
def s11d6_1:=s11s 32 [0x1830026676474082658f011c63a24c9cc60ddaa63f980605eb02958162dd875b06fdb398a0412edc9c4245faa60030db975a05ea0a1a052afdfb875a048827f]
set_option maxHeartbeats 0 in
theorem s11l6_1:s11L6 s11d6_1:=s11g6 (s11h 138 80 [0x1406aefb587ee226fbbfef23adbfee6fd7beeb27684b46b20457f781ac0f894fcacb0dbf324a2bf2ba33edb79342f65fe61af57dcdf9ecb6b32361812e5bac705b6d7de7b2d1cc8fb5e8f9ba3e96ef0fbdef576795059be8c62fa8bbb60b6d3ecbd9abc732c303c3ee636]) (by decide+kernel)
def s11d6_2:=s11s 32 [0x9302858a9800c31b6c6edfac2f5bb0a56aca3d81d6c09160dfb76ff213ac1435ec405aaf26162362fc2f502955e1d64202453f7413aa1016aaf40186dc2957e1d65b8828ddda3f982377d]
set_option maxHeartbeats 0 in
theorem s11l6_2:s11L6 s11d6_2:=s11g6 (s11h 105 126 [0x15f7a58239f87fc4673bfd5f79afbccc8c7035e5f20475e57d3016811f73fc4657a2c1f374cd4642321e280bb86e31f338c1fdf1f6a997bac56a8e5e3280b3b9bec33ef90f0caddee2262ed9eddef25e6]) (by decide+kernel)
def s11d6_3:=s11s 32 [0x12227a9f7024455516f40a0d182fd523f7007f0917d983f13d4f8aa97e00c36e17a814abf0eb20911bf4dcd8cc20758fc2f55e1d68122591497e33e9eaa60040c109e91d2c308301ea7fb]
set_option maxHeartbeats 0 in
theorem s11l6_3:s11L6 s11d6_3:=s11g6 (s11h 140 159 [0x443b8b7058b4ccad2cc23ccbcd6e1d98484a177995ddb9dfb2d91d8cc90d7ed761cbde6cf78add66370602437e112936e6f0edc3b4dc83e88f747d1e31462236ed7845bbdb173f7bd281fac3601adbf54d87ee22effb8cdcadbfef236a9897f83a26f5f74d134a1253dcfc51e]) (by decide+kernel)
def s11d6_4:=s11s 32 [0x7a70bd4fa6587ec1800c30bac2f52f4cd4fa659842d51f8a1be84e8fc50c2f50002955efb87387e00c3050c2952f5c147ee1ce6102f43f0061b70a528f4fde951f7968984304001d68b7e163c7e51e1d69b8489e9a09e9f]
set_option maxHeartbeats 0 in
theorem s11l6_4:s11L6 s11d6_4:=s11g6 (s11h 113 180 [0x2651e656033816868ca519bd030c0da31902b04779f53e8c0cd1d0330618be629df819400c900640031c0c0c6006286131c1818827fe0955fa91ba061861818407fe8818200c003678ffd11d68c39feefd63593fc7fa3805e0b166940bc005e8676cf2817839f6490605d86f5df3a8dde65c93ac5e1e81742df99ad]) (by decide+kernel)
def s11d6_5:=s11s 32 [0x5c5099e3f7f7410018459309563f7f7a93f0011ac78003183e7dc0018a8e001054044fc21d8480376e85180181c7debd485c31fbfb0b330895202547ec10005eabda4cd0bd5f]
set_option maxHeartbeats 0 in
theorem s11l6_5:s11L6 s11d6_5:=s11g6 (s11h 132 61 [0x6b037001b400b5006c8035c00da00d419ff580dd006e001dc6bec06881a7e0320181b600da1d035800d200d303033c01983ddaa06c861fb80f800a00bfc0d715019417e03b8035801a400d00ed32f7fee3f01a076ac06a8035001a600ca005806034800ce1db3c0d105f60578181a000660cdf5bbd0fe80ac183c0cf02fb766d,0x19c00bb005b877fdcdc0de0563776cf6195dfdcdf6281360650268316dff7ef40dd006d82819a00b6155fe037003543]) (by decide+kernel)
def s11d6_6:=s11s 32 [0x1e0014a0fbd700057a162fdb04ea85f4404aa0e2124fc0026dde0298a0fbd1d31f88578211b4fc41bc4dc121c08fc02dc42fc1063addec43d787ad0b963f1815dae49185c75ebd584d11f864987b]
set_option maxHeartbeats 0 in
theorem s11l6_6:s11L6 s11d6_6:=s11g6 (s11h 66 223 [0x66b20a764d9df66c10aa36fb33d987dc058b7737f99ba1fa1f5114fc3287f333593f10bbf308cb37ac5f26f5bd5eb7bd]) (by decide+kernel)
def s11d6_7:=s11s 32 [0x1b710dd8264d9842a3ef78bfb0bb688f806dc4376097483e661c25f003aeaf3d90b9a3f608015e13abfac9d0de3aab90262f6a8f661a3d7460bf548fdc02fd922e1314dc2287f]
set_option maxHeartbeats 0 in
theorem s11l6_7:s11L6 s11d6_7:=s11g6 (s11h 118 227 [0xfc0366040001fe1a07f0281d2180f9007e803f03340fb1503a001f400f90c07c0603d401ee00e70077877a81ea00f6007a86ac0f400798afa079003c456d81e035ed5b6c07781f5aa9b01ce00ef1d6c0ee06f2f6bcdb6fd80e70d37ef5b03b8076fad581da1a1fdf5b03b001d6180ea15fbbbb697a503a401d03ac0738ee7e6,0x101007d0041057e0808040c01f200fd00810040401fe0]) (by decide+kernel)
def s11d6_8:=s11s 32 [0x2cc8fdd0667c9006edd0a5001d20fbd70006ba7e166bb4d390bd7b71fba58c0f56126050b1530030275828621804132c7808e31d1264e6306ed531fcc002604ac87b]
set_option maxHeartbeats 0 in
theorem s11l6_8:s11L6 s11d6_8:=s11g6 (s11h 163 261 [0x242304485c5b251046d35cbb89eca9df4eb7ec5e4fc6b35d859bc7b07c7e3735446f278a199f3b3721ad0c5d1be631af9be373b3d65171d7bbe6ede0e0b7d557b121e93796f936fa6a48219d09be71f1379387e5beaeda8d54644ef4afc82afc6f5c9087277bb6de37e9c4b8c55fa712e6db27fbd35cb71bab8df6dadf77abd6,0x2b939cdac44fc2181af9f4af9]) (by decide+kernel)
def s11d6_9:=s11s 32 [0x21a42cc10dbcc5020976d4e2125c9fb44f8efa08697ec1800136ef014c5f57067adc4347e44b517a5da3fa813abd29f04c23f193429d0b15d8c9868a757e811fd880b14fe8485dae78ff5487b]
set_option maxHeartbeats 0 in
theorem s11l6_9:s11L6 s11d6_9:=s11g6 (s11h 83 238 [0x547f6050847b47828218140009f8604f8027a18c8409e004d415b3ac13b0c09e004ec026818132009806cc3c13a1504e467eca09c0aa78f04dc3363c1351582681dc1330c098804c802621ba098060edd6b272d46097804b87412f0097004bc025c1be37576cbd]) (by decide+kernel)
def s11d6_10:=s11s 32 [0x3f11fbf794b93f00b72c8202fd0e0c7ed09f007b6db9e892e1554fc65d1a13e0024571f021a42cc1051969726ed09f0099b7ecbf04b71bb4f4104cb1e0238c6c49939b719752e68ab822a177]
set_option maxHeartbeats 0 in
theorem s11l6_10:s11L6 s11d6_10:=s11g6 (s11h 118 324 [0xc2f6ab365df999ac022282dde208bbe8d7bbde7009098b0f8c79b838bc854461f4a689d9806c5a3c45b631f20222dd1e22ee435e68fea18f6af3763cd46a1c1f1212dc45947c0c09184e2bcb0b8c8d8cccd48cfb79b2b1a46c79a5a589f6]) (by decide+kernel)
def s11d6_11:=s11s 32 [0x18dbbfa8a6086aeeb872ea01a23e117ef000a4fab8b0cb9f3e9aa3f7ef48feb867d3d684faa60040db885c87ba3f7efe87f5c32ea74217343e7da2912105b68589f87ab09315300085c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_11:s11L6 s11d6_11:=s11g6 (s11h 110 356 [0x1c3e6725bd3324e18cb904c6483202e231e8fe0898d7cfe67d796ebb6ebf00b37689989148fcfd5a6d9db98c7ba8e74780d43b47e7dd4323cad5e66450056c66aa489ed997add332ac23afe68fec7918229a189c43d8fe8f9]) (by decide+kernel)
def s11d6_12:=s11s 32 [0x68be2b67e5a63e19e0d847e3be32e9f5d31f886bdca3821a37a9f1f93f70435f450fc65c8435a27d744281fd7192a7ad1522e013516e11ac0ca5c32ec78b9a2ae02121d046043b09005c7f7]
set_option maxHeartbeats 0 in
theorem s11l6_12:s11L6 s11d6_12:=s11g6 (s11h 117 375 [0x58f1b5d328ffae9db5c1940d66d76064c68b6bc3b479b990a4466723ddf85bc8f270cc064803180186064ae062c030a1a64ae06383789270322018a00c40061003023819000c686f0dc473818900c181831e2418e00c68d12933c7ab80c60062c031401890ae70310071e9268830e018600c2885018409e0c1855018000c10e,0x6065c032c01950d0f50f8b13f43da346064c36bb58194]) (by decide+kernel)
def s11d6_13:=s11s 32 [0x2820d7d0019e8f41068bae0b020d1c1064e8ecbf1bb5e9c4249f8004dbbc053020cf9e8023d579fa82640447a9f8057a622570480023e87e617547e811fd885fa647f60847d7ed340f75f]
set_option maxHeartbeats 0 in
theorem s11l6_13:s11L6 s11d6_13:=s11g6 (s11h 74 408 [0x1bd5f1bd28bcc7a6e82c9f7a5aa8f47622bb0f73e963db71ecb1845ddb71eb77ac1f5eeab87e49d012b733ddc682a3d1c908c7c3e91f47d6]) (by decide+kernel)
def s11d6_14:=s11s 32 [0x7455e094efb4520869bde119a38f04cd3ed080a0e8afcb2204108e95e096eff452fdfed64e86f7daf0f27a00ef6135d0bbc3425285904584045f8a0837d]
set_option maxHeartbeats 0 in
theorem s11l6_14:s11L6 s11d6_14:=s11g6 (s11h 166 416 [0xfe72515e9234949c5676732627618e9844d2d77c56e4edeb359db7db270131a7dc75da2243024a15a5779b672b497048c2b1abc5c1cec567609089b676ce9fe6cf0798bf4bda4e9fcfcaf69cc7d33323f98c0a0b38c09689dfafcedb256e4ed6e666f1653f279ce66bf7729d2c4980732b3bcf3b7ec542e7f3cecdc56a93addd,0x715c55f4]) (by decide+kernel)
def s11d6_15:=s11s 32 [0x4eb25e8dc8fe5325b9c287e082658f011c63624c9cc2cc10c9408b751b806026067b26d45564f433d3700c0479909926a7f285c6af00a7408202155e5c63f233413347880a1fba094bc6f]
set_option maxHeartbeats 0 in
theorem s11l6_15:s11L6 s11d6_15:=s11g6 (s11h 110 67 [0x810011802900a0db861e70404008a23dde65cec0ef806d8036a01b900ef006c803ba0ac0ee006c403b601d9030768141ac00ec81fd9bac9f5981d809cac0d4806a00c1d700eb0075403a801d305a7c1ce00e30683a40a0e780734038a1a0e980748141ca00e48071003561de79cacd9d3e0df0074433bcf3839001d00c0800e,0x9837a1bf6607703bcc10300238606f032bd3406e003c001de0]) (by decide+kernel)
def s11d6_16:=s11s 32 [0xbc503ce12dc3043e81042fd3202849b86c90042a340f35d80d885461a0f35fa044c8fec16c47e11aa0019977411831b77f514bb801cdad264b72591ffa5b912b25e931bf]
set_option maxHeartbeats 0 in
theorem s11l6_16:s11L6 s11d6_16:=s11g6 (s11h 124 446 [0xd83e803f183d801f100f9807c803d406d07a407e0f88183ce01f00ec3f4abe03de03f183d801e800f7028da55f060f68183ca01ec0307ac03d4060f480fc1e803079c03cc060f28079003ae0bc078c1880ed007607299c1e400f18078803c201d60661738c1d506a341e200ea03726c683c2067214eccec0ee84f3f3559a0456,0x1fb00fd01b41f90ee2f8307e003fe2a507f80c1fd150ec0fe07701fb00fd0183f21dc6ea0fc007dc03ec01f50]) (by decide+kernel)
def s11d6_17:=s11s 32 [0xf0a3ef5a3671fc0206bfd1e42a50589f801078faf704179a3b2fc6ecf2f47fc0e2124fdf9c0025dde023d30fbd6834d03cc123f4cae808f1f0a4c7a0ab27e81045e4dd67503052e81044277]
set_option maxHeartbeats 0 in
theorem s11l6_17:s11L6 s11d6_17:=s11g6 (s11h 118 387 [0x56d82170c507ec541ea059783f42a3978c1f90ae0f48085807085404280a02d87ed084c042402110108008300412020f010400818041c020b01068081c031e1b07a00418020b0c0fc0079c03ca020a0104807b403ee01e601040081c14610301e6307b4040a02040102808103040603e4c54d04021534518404020101c2001c3,0x6a7a107d403e403841a2a10e04fd761fa10d8607b00434021a00ff0283fa2a0f580e307f8043201fc06e772608640c2180]) (by decide+kernel)
def s11d6_18:=s11s 32 [0x7febd087fe8297a7fa3f2252e813a9e88e9447bf1ff42374f489d323de8742049b28d2eca2dea1fda113a7ea9803a2ee084751eec3fe80ab1f1e846043b092800c5bdb1e14b6803674bc21fcf0a7d]
set_option maxHeartbeats 0 in
theorem s11l6_18:s11L6 s11d6_18:=s11g6 (s11h 67 494 [0x7ffb359b1f7fed9b366cda2dd044a1aa0ffec54e1120084c043c3384481821a0111808880432021f0110808740440021f010906578422193b421e010e860840276841e1384360bccf9a775bf610c0083827e901f60c0f98e]) (by decide+kernel)
def s11d6_19:=s11s 32 [0x36b0fdf9c0026c7dbb444286d2091fa6602acd8f9eb0479e011020844c427e091f008086653700828617285ea1a3695fa047f6217e991fd820b947c10b42176c3a6a7f]
set_option maxHeartbeats 0 in
theorem s11l6_19:s11L6 s11d6_19:=s11g6 (s11h 71 550 [0xd85bd362590fbe7763596c03c2d909c43d51b0929d7cce507b3e198c946591f0895aaed9f9c62263c225197863e28cbc31b73e]) (by decide+kernel)
def s11d6_20:=s11s 32 [0x8104067a1b683e2a0c1afca2dd32fdfb825f8a2f41067b6e46b590446819e2d28548008255f0d0574343068510104aa060eb2088d033c2551f8460c5bc00a6b422fc52112a04eb67d]
set_option maxHeartbeats 0 in
theorem s11l6_20:s11L6 s11d6_20:=s11g6 (s11h 126 572 [0x42ce670f846b21fd60f61eb7485b4fd4493543d125d0e5d647f1164fd60fea77654da7acd16078890cd61ceb543f8854c6e9787290f3307a0ce61ec1cadfcb77acc1e1eccf207b707f58a63639ca8382ca3a29f8ba359299d947875d89ce28f84a4e]) (by decide+kernel)
def s11d6_21:=s11s 32 [0xd49f8008d67c227e00537be8ab2c4082a547e00a36f6ab23e88765f8ddd65ea0081c4249faa60004dbba98a0412f58fbd701112dd643e7a0c19027cd4076d647cb0f921f1c3f04446db9f1d67f]
set_option maxHeartbeats 0 in
theorem s11l6_21:s11L6 s11d6_21:=s11g6 (s11h 81 575 [0x2764915c24501298cd1b091004a614c0940049e06dd0f28d8bdab4bc3d9640ecaa7599c6094804a41bd2b7ec1288093031b8c0212586e872d5ffb07b661ef5241d374dc094473c956ee76ed641533c81e1240e]) (by decide+kernel)
def s11d6_22:=s11s 32 [0x700047a161fde0811109d3ef5c108068388493f000977780844661f7ad258a1b790225d42df0fae070e0916947e016e217e088e5370036a8faa1a5dd1b547d30d1b7afc42021b57b]
set_option maxHeartbeats 0 in
theorem s11l6_22:s11L6 s11d6_22:=s11g6 (s11h 121 596 [0x3b897ccdceaeb87d7d79e85674b2fe3d25e5271be04a4573d3b3eaf8a4a367207e11af88c212b1b3738c6524de6948421a9d2821e63273a504443f18d793f4b0e7d5514fc63032239f48bf9de7c3288d585c78b2f28f32f0fb31c78b8847d5cfa47d5]) (by decide+kernel)
def s11d6_23:=s11s 32 [0xe2124fc0026ddb04884bb7a62e871240a62381dabc2808bf7800537ab0fed857c2757d10fbe8388493f000977780857e61f7afba6efb60212d53f0a95df4fbec8fded864a7c21fde00111147fd]
set_option maxHeartbeats 0 in
theorem s11l6_23:s11L6 s11d6_23:=s11g6 (s11h 73 611 [0x499050215c28a18633c289093a0a203614380a14416828615fb65b4285030a1005061a30a083050230c6cadb746ffd9baf09fc165f2f37b579b05002b6850019b309fc5427e013e809f0573f04f618427a01390671a84f213d7e]) (by decide+kernel)
def s11d6_24:=s11s 32 [0x84295988d11da04ca1c424938bf54c0131b7295423b048388493f0009b76d305adbd2e1431b4fc244f4d8f02444f59f15542830480994388492717ea980181d67b84882987fd]
set_option maxHeartbeats 0 in
theorem s11l6_24:s11L6 s11d6_24:=s11g6 (s11h 144 72 [0x3400e000cc80a7001c818299014b877066005303a14200a6c374282014d00f0a6401c802980560a5c298d9852a029401c2900c05700a2c3428c0145866852c028f0518526028e0028802b45b852c00a2005b864502950146876dac294050a4c35b852419bd0a44561480180a2028f014700a343015802850a60518005861458e,0x6e0aa0054e02a60cef3cedfb342a50c15200a8c3051002a200a00017005420aaecd604fc4be56d829f1d60a88041200ac002d060a80053c1b0a8405401bcca14f8370a7867089401c2019a014900a740785]) (by decide+kernel)
def s11d6_25:=s11s 32 [0x38c9cd7aa60004dbea4245f8a79663f777fa459b719f20413284802cd7ef011c5361139af7821eeb10927e142c54c00bb882cbd8209d4305faa47ee00a6167f]
set_option maxHeartbeats 0 in
theorem s11l6_25:s11L6 s11d6_25:=s11g6 (s11h 100 681 [0x17f21579fcc55dbe5757aabf373eebcfc4242499b9957173b757f6ebcdbf62c7b7eeb9257f7f009b90cff3f88cebcde64552b73bccbc6f9c894537ad7ba1ed5fd0b76bf96ab8ee4d784ea279386a5e422825bbbfa9bd5e115b516e]) (by decide+kernel)
def s11d6_26:=s11s 32 [0x8c24bb8018d9bc00f5742983b2c10d6ddfd472ee002358d830267e52fde0238c6d39af10750060dbbc00fb089f8018ddbc00fd147f780010e3e7afbcb1c7f]
set_option maxHeartbeats 0 in
theorem s11l6_26:s11L6 s11d6_26:=s11g6 (s11h 238 698 [0x8345ebedfb9ad94a45fa6f954ae65be391a5bd3231fcac41e99592274e729c13728c9be0e52181a9099943f56d2c0d8908daabc8c3191e675398a6d4bf98f67819fd5fde33f94855fd581f1e96d9945ce5e764b9ec7855f2dd78aafcf2382997df17619f513fb8dde994f28ea64e30f60d74bc3696539bcdc4bc25fd84adf15b,0x6d1cad7d12372a4a1935abd5e62429e87e33586ba3fd37d33e3c5e75be8cb913f173e11f69464ae2996e92fd329d3e81e99b7cccb3486a1c2a65d97f70b546e237d5199a3c6a85458dba40589c2c51b49fc8e93c2a]) (by decide+kernel)
def s11d6_27:=s11s 32 [0x4841d3f6c71939835efee82192a7e132c38c24c9ca980105650ffc863adb846b1f5c336efce242dbbf3854b0a65408a5d8da530265b77e738dbbf3ce3dc002087f3]
set_option maxHeartbeats 0 in
theorem s11l6_27:s11L6 s11d6_27:=s11g6 (s11h 204 793 [0x72ca349224f94e348853fa89d58eb30f852af9940e5656d217cdcd14b76f9dfbec191395b28dcdd87c1937c8228a1959410f9e06904ac3abdb63194af20db84236ca4c8a2be56dc9911ebe16094855d244215134a1b55daccbad147904d45790f9ccf80378a812115eaa4490baadd4959339fa514471746d1e437920cab2f5fe,0x1d182b352febfeb93fed803daf26950ca065d372b1c9aa10d7311cfd521ed52b5e79987d1354dd07feb1bf4afdddb37e589fb29356d26596edf4d09085a328ce4994254844aa01590b14ae46c439185e2188a5]) (by decide+kernel)
def s11d6_28:=s11s 32 [0x7093eb5a17eff42ac7f2443ec6db8133e532852e8132bf6c71af58bb9208ddbc24fdd0bf78482ad7d04bf7deefe48c0a704c9f5ee022385fca9cdb9e38240839c7f]
set_option maxHeartbeats 0 in
theorem s11l6_28:s11L6 s11d6_28:=s11g6 (s11h 182 720 [0x421a300d58069e034d01aa80d5006a20a1a100cf4062e29d5221209ba1a980d4806a2034501a800d3c3492207b74a18b01b434401a700d34158a7f01570d300696034a01a480d20068e10c0cf0068003461021a280d105b8686033c0d8684034108218aff3f9b819f06255bf55a2abb2fe50b4c2bafe1910579fc3401caedde,0x36501b200d8c06b6036201b086f917bb0a5e26cfac1b000d7c06b61864df29713048b2d26c35e0df86b6035d0dfa0d703b6786b61874dfa975315834dcb68a1a60d786b003531994386302b68728696035901ab80d483435501ad0cedc35416ebf86a227f71621382a5e4bf9f8433febc35907e068e035601a800d3806b00357,0x3e19f8330ac41b382e5e22f5836605c]) (by decide+kernel)
def s11d6_29:=s11s 32 [0x302bb35f44a545a747e304948500fe936f402657b04bc680a947e14d48652711a371429942975fbef6ff09938b7823714fc910fa34f7f720549fc93bac1f927b709047f]
set_option maxHeartbeats 0 in
theorem s11l6_29:s11L6 s11d6_29:=s11g6 (s11h 94 862 [0x1b98612adb761630de1ca6f65036f1992af36c36e05520dc82281b906ed6ae1b88570dc0159d87eb696e1b786f32e45620db81681b680db0398761528fc5750cd64c1b30e8395c8b32d6dac36a01b28e839492ae45586c833841fdfe4a572a83d3bfaf62c229bb9d06d633c24ab2b561b502516fe1b18e]) (by decide+kernel)
def s11d6_30:=s11s 32 [0x208dd7efca1fa0bb74195f00c1b778002376f000a6361c99bda47f003b6860803b2bda4dd2ec80a8608006ed136c38092f51a5e53f821f75db8092ed1a3755f9bc8277]
set_option maxHeartbeats 0 in
theorem s11l6_30:s11L6 s11d6_30:=s11g6 (s11h 109 884 [0x57025d29bb8872d6d01ac45a56277dcedd7c224352c91728fe9d8bcb089096e8a376de1b17eabead5f5e69bdfa8b5acb13a6efe52feb17aac7ae2b34aeed1321e7abab76c599dbb6b2c695e6ea2ab6c69a8aae65afa5b5ebf3eaead]) (by decide+kernel)
def s11d6_31:=s11s 32 [0x59d0fc4a52a5bb42ce87e3291f846b032ae00236ef003d5b0a6dc7146d428c400b31b5228db842c9f94589b881394bed3f3a347d69f08bf7de597e22d2bdcb49be9f803b91b967f]
set_option maxHeartbeats 0 in
theorem s11l6_31:s11L6 s11d6_31:=s11g6 (s11h 94 897 [0x3a0985ec9abd5d995f5601aeb1129709a435412fd2895ac3fa796f3186b99ac2a234e65acf904bcaec1f9bce82d9bb56d010e2256d7c5cf5f678b166af57a872abe658b53781a66b79dfb0255e6]) (by decide+kernel)
def s11d6_32:=s11s 32 [0x617c4054ade01626efec22fdfe8a3f881cbd38d02cb1022920004ea19082c42413a8106429f84e900a7a33a211f588497e28616a9e84eafce2c9fb881b141610e0016d4fde007428fbd704407b]
set_option maxHeartbeats 0 in
theorem s11l6_32:s11L6 s11d6_32:=s11g6 (s11h 99 909 [0xd487b7f6115088bf4f8e5379ff6ff9db76de3b573304a598054028fc65cfea03d9e5e9b27e61edff70a450137697a6d85a92115beea928456e4632826f7faeb3fba5915361ff618b93e9090ea1dba414ae9b7580a69c93466a62fc49a9]) (by decide+kernel)
def s11d6_33:=s11s 32 [0xf77d200112a2f582d5afc7dd766f2421fb51fac2708fc4064a76152820e8fd281324b0a4517a4179d0ddcfeb03d5375955fee108f923774fdfee83f880ab4f49050a6e20f3d0e3c7eb1526efef51083ff7f]
set_option maxHeartbeats 0 in
theorem s11l6_33:s11L6 s11d6_33:=s11g6 (s11h 86 154 [0xa87540754c16a0dee072b0fdc2d61d28ceb0ea00752039e01d40d7874a02b001cc0053c143a71af0e5c3665e9439006e1d3060e947439f01d1001027c543a405c3a4015c00e501583a3008f860e50023e009e19f8744338742011d004e80e8430238011b004e00fd0e7c2bf416601d00010e7c155d8b5e]) (by decide+kernel)
def s11d6_34:=s11s 32 [0x166b7697c5170c2cd3f780051959f7ae004c74fde00407147dead987ef1f9f78ee002359f6c28b2fa005850110952468b5d1356927fa976193e11762907204f40262a3ea9007a5baf787a5ed7f]
set_option maxHeartbeats 0 in
theorem s11l6_34:s11L6 s11d6_34:=s11g6 (s11h 102 413 [0x3be01de80ef0077603ba01dc86ef5a5da5eb6ebdfe9c3b40d6d7dfe1d98adb0edc076c1b0ed4675876803b301d8837b070e02b900d704c37c0560ec8076203b006f0ec0142b50dd615a00e60075e1997ccf5b318caf2f43ae010d865183ad0c1d602fae9c3ab0566c3ac19f55cfc456ac387561821a05671b3f530098a2fe]) (by decide+kernel)
def s11d6_35:=s11s 32 [0x5ebc0011ac7800333af00046043a1246c30730517b09b57f910b5f5fe4004db7a11092fde0014c10d1c9e8a5f885a3fb09b1fc07e08d3e5da0b720460c3dc07e147f5]
set_option maxHeartbeats 0 in
theorem s11l6_35:s11L6 s11d6_35:=s11g6 (s11h 161 959 [0x6118d9fdf2e198ca8d090854ad0fbb5c5425736bf353e647148d06533299d1184a7188e606468126616d748726239d1e12176cfc1914fd5233f570f3e6b3c96b07035ccdb3faaa581262c9e9bd711f6a58462d036380ae1cb08c605bc3e9794b7dab21ccd429db3d8b1caed450cf25d4fa2181e901112161e712151e7151961e,0x6b08d2e49c07c0484ad7688a8a149c7744bd414a4784a4c69594a4a862]) (by decide+kernel)
def s11d6_36:=s11s 32 [0x10e8491d0c625cb022dbd78d6bfa8efb033d8196c0c560409800a2853ef42047ef00046b1e000ccf844245fbc14b7800814045f8a1d94f45353e43abf1bd00808d210d0c8f801f94086847f]
set_option maxHeartbeats 0 in
theorem s11l6_36:s11L6 s11d6_36:=s11g6 (s11h 194 995 [0x86af441fb0cca1edfb1f099245f1058420fd4566647ca4ebb588a6e1283f415b66747d271d406a6d59db0fcc3359c85372af1626865db936d9bd07ea03f40d1a0fcc31381f88adba5cc7d20fc06bb1ff2903f21987e2067da0fc033db6ed1f88ff87d818fd52820fb854fe5ae1f68acff5c1f700fb414ff4c4a37587d81005c3,0x8109e283e9020a8721081603fe01fc029e492745d39d29234c5c414079a2129d4869eb882635da2090104408201b7fc40e0c7a21028081a3a2060102c08140409135a9b10810040709f44061ae2028101074b880604020dd62288020620000ffc307fc0f658a2c4963683fd01fe00fec143fa0c4e170fe4307f00f7430fdc6bd,0xc20c82faeea07d01b5c418020b8105]) (by decide+kernel)
def s11d6_37:=s11s 32 [0xcaf8060db92189d8420050e9f890a054a083a25ca045a0efa065a062a040a142a18eaf5e0008d63dd77d7dd0cde890b1fb42a5bd7f51075f400cab6af7a0182eaf000a087fd]
set_option maxHeartbeats 0 in
theorem s11l6_37:s11L6 s11d6_37:=s11g6 (s11h 205 997 [0xc42a0d10440808040301ff80ff007f2184290722d76eb88360414072a6ebb442107324da9c42502100105c1ceb5c4280dd7107c082c2ffeb884e0426021281078084804231ae211049508341388420420020f81078083412c2db99e1dc926478271d081c040c101a100807f41da7ec41d1a627b70bd62610700836041a077ae6,0xa8c22101ad4438021b835130cd54510d837b931843506b2d76886811e5ae6da4c4331aed2eced3f59ba21904f5fac5d32a710c408600bb4b86f266bbeffda7eb34acda6990df42178d72f79af69c42e1d63810895842d0d259870a48508240ac92101c080a040001fe82fae20e02e712103408975c42c02158b533438d244b5,0x54d2421c81050756b10e838c8b32a6c437158872]) (by decide+kernel)
def s11d6_38:=s11s 32 [0x246815a863abf78002358f7ddfc333e242c0a96bc41d400655b76ff60a08132bb801234fc327c2043a763c29f1e347fa366bfdc01011a8f7c317e152b7921076ddfee83f800ab4f430c5f]
set_option maxHeartbeats 0 in
theorem s11l6_38:s11L6 s11d6_38:=s11g6 (s11h 163 1080 [0x4d85088a044a158890044610b26e1124368235b4e2240adb4ec3859088e2a2230b3d30e16559233d5690a430443021e8acd6c2844505aebe110808782b3586ad85544411988880a4d2ac4400862d0843f08a5622182e221011040880043f06aa4856589da17421f010f408781b2c85d56c93da6d21a449388761234b82e796be,0x1588ac0cf4c22a81154671150728c2222981148556e52b2ab96bcbaea11305654691e93e5444451022802e92dea57557ae7ebc844b0d889e11b47e5095a388ccaeb113823a8d4372bac44e02268392dd046cec6c44c02258633d242b36db3]) (by decide+kernel)
def s11d6_39:=s11s 32 [0x1ae9f9f28f4d757e97e400f957ae0040bb20cbfc03f0bb5066ff05fa71adc7dd06057e9929b8548cab0eb76b77e61929bb008d55c0504dc48502a5041d1fc504ed0265036c82062a091bf]
set_option maxHeartbeats 0 in
theorem s11l6_39:s11L6 s11d6_39:=s11g6 (s11h 113 635 [0x8a22b0cd8085839e2330e7d7988ca0450021d80cd408c8042b199446202278ac3340231810a45be66fb70cc8086c33ac462022c8a8660043502308109c08c0044e05ac45f022d8109408c02de51422f8117808ba045c02120116c676e22d0113416b108c1bdb1164575889e02c90d88b004570d022115c335eb387e6039d1de6,0x1adaedc33902168cc453030ce027d711483066e13b44391585a803e415b6bcc46a02348ada2340119c0]) (by decide+kernel)
def s11d6_40:=s11s 32 [0x5f35f8548fba7da31f4375181468f55172c6051fe43fb87f51f854a6cdfd138509551345761521929f68dfd13843251a25544d10c947f309ca1a3153fd0549b92d48d1efa255ea7f]
set_option maxHeartbeats 0 in
theorem s11l6_40:s11L6 s11d6_40:=s11g6 (s11h 55 402 [0xb75c5344621af0ddc3437701b98cea1bb8cc46e0cfeb3166aac22f8688b8046d013f0ef445b0d116808d8027d0c13e0eb35a9f4a5a2d7e61cf82e711ac07400addd6]) (by decide+kernel)
def s11d6_41:=s11s 3 [0xe0fba60a2f9bf]
set_option maxHeartbeats 0 in
theorem s11l6_41:s11L6 s11d6_41:=s11g6 (s11h 9 888 [0xaeddb6fd9a7d6]) (by decide+kernel)
def s11_d_6:=(((((s11d6_0++s11d6_1)++(s11d6_2++(s11d6_3++s11d6_4)))++((s11d6_5++s11d6_6)++(s11d6_7++(s11d6_8++s11d6_9))))++(((s11d6_10++s11d6_11)++(s11d6_12++(s11d6_13++s11d6_14)))++((s11d6_15++(s11d6_16++s11d6_17))++(s11d6_18++(s11d6_19++s11d6_20)))))++((((s11d6_21++s11d6_22)++(s11d6_23++(s11d6_24++s11d6_25)))++((s11d6_26++s11d6_27)++(s11d6_28++(s11d6_29++s11d6_30))))++(((s11d6_31++s11d6_32)++(s11d6_33++(s11d6_34++s11d6_35)))++((s11d6_36++(s11d6_37++s11d6_38))++(s11d6_39++(s11d6_40++s11d6_41))))))
theorem s11_l_6:s11L6 s11_d_6:=(LA (LA (LA (LA (LA s11l6_0 s11l6_1) (LA s11l6_2 (LA s11l6_3 s11l6_4))) (LA (LA s11l6_5 s11l6_6) (LA s11l6_7 (LA s11l6_8 s11l6_9)))) (LA (LA (LA s11l6_10 s11l6_11) (LA s11l6_12 (LA s11l6_13 s11l6_14))) (LA (LA s11l6_15 (LA s11l6_16 s11l6_17)) (LA s11l6_18 (LA s11l6_19 s11l6_20))))) (LA (LA (LA (LA s11l6_21 s11l6_22) (LA s11l6_23 (LA s11l6_24 s11l6_25))) (LA (LA s11l6_26 s11l6_27) (LA s11l6_28 (LA s11l6_29 s11l6_30)))) (LA (LA (LA s11l6_31 s11l6_32) (LA s11l6_33 (LA s11l6_34 s11l6_35))) (LA (LA s11l6_36 (LA s11l6_37 s11l6_38)) (LA s11l6_39 (LA s11l6_40 s11l6_41))))))
def s11_x_6:=toC256 s11_d_6
abbrev s11L7:=LevelN true s11_T 7
theorem s11g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 6 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_6 Wp hs=true):s11L7 Wp:=levelStep_fast (nx:=s11_x_6) hs s11_cfg s11_l_6 rfl h
def s11d7_0:=s11s 32 [0x305d68e180bd46850cc23414a460a3d1c301d68d048a0dfa165fa047f6210a2fd323fb0482be9593a23245c610022211f82f73f1510fb8abbf]
set_option maxHeartbeats 0 in
theorem s11l7_0:s11L7 s11d7_0:=s11g7 (s11h 338 53 [0x9f7cde901353b46374bc9c988fa5638f8739e4caa6efbdec5fd63f48da6bd29e4cd8f47e971e99997539faf248eea9fbcad1fa4725615525a3f578bd35ea7cef641ac7eac8fad3599999ab64b8f33de2f114acfb9accbbc5f6e92c7331f9ab5e4fbefaf3278fcf5b8b332efaf357a45f32cd96e484a598b7d511ad6397d58f35,0x3efbfdd9e496d2acf90874452292a8735e2c927ef913538aee3d472995ebbda8954c83214d3399f5ef54663829f1b8ef1f2f392c3c7d3e2a0c49d991b8b90f1a4d9ba0eb1e544fc4f9df4b496e5638f8bce2ce74bbfbc68d24d4751df0fc737cf51db67d8dde4e4726157bc4a2c94e75aa3af4b7a7df4cb8d0f45fa2b60bf2d5,0x205]) (by decide+kernel)
def s11d7_1:=s11s 32 [0x7e5f88404bbac9d11922e90bf0e11f1d703aa04c400208404a11fec08d8137018e1c12140a9410741954608a90027e308e185f7470c2faa175bf]
set_option maxHeartbeats 0 in
theorem s11l7_1:s11L7 s11d7_1:=s11g7 (s11h 271 217 [0x2e049655af4cbd5c4c871ff7f34c8bddfdc354dec1fbfddd9d77b17e46aac7ab787cd5aa7c3e6e6c7ead63f4a7d5e9c88a399163b2016be6e9a0f0f9ab25f70a5597a10e89353de6acd7a5a9fb779cad8d6348f449c29b9ecf42d24551bc711eceaf759c41a8f284cf374f33d42154b47e24d1389b9acf6b9f6b9d5b51f65f69,0x3df13f1f9a4ff77a64666704a42feb33333d31b1441188abc9a1a894ef7f2f4d0b58ffbc9ceb74b4cb4a5a10691042f996c88bdde4e3736b35e819effbdf25eacccced8efecd5bd23432dcf094bf14139065a4ef7b0c09704bfaf4c90a0bbc5f]) (by decide+kernel)
def s11d7_2:=s11s 32 [0x3421ab90cb4182fd523f7008591020825ce902fc0f6d02457e516e997efdc12564e8b9081041fea565ebfe820303427e3221fb0b10608a900487f]
set_option maxHeartbeats 0 in
theorem s11l7_2:s11L7 s11d7_2:=s11g7 (s11h 339 240 [0x2b80b5056402b013a65d416009d415c05c72ea982be015e05c7057402b8015b05bb4c15a03056402b00b8e09c8335024a011b06e9b60ab805581ba63f827015da1caec11a06f6c1550af505507415300a90f609e005440284013711e0a80053c34705383b04d002583d825239f5829a014c008e804a07b049014b0464023039b,0xf06683143d8312018815061c162981681d0618030a01840d5060c02fe018200c0806000bdde0bf805f8302fa017c00bd805e802f2017800bb805d802ea01740d05cc02e42a0b8805c01609502cd302de016e1ec16d00b6005ac3bc5f05a802d22a2fb02d0016705992934e9e0b30631d27b5415a034c16415058c02c41305840,0x402d201ad00d602c1ab0c0c80a52a0c2805cc6706a83035201a800d18069c0bc1a601c1a500d20f656834605e0d100684034019de60cf8a833c03833a019c00cd87f019a0506640330017a00cb805b83b0658032a018f1ca5418400b90604ac73e2f0650032601920c0c880640031e1818e0ef17831a018c0d062c3bc11600b,0x3941fca9418600ba005ac039201c800e3866838c01c500d88606b4763d41c4066a4cde0c05a8278380181c300e100704034a019610a038001bf00df006f4341bc00dd806e8036223837201b100dc006dc036c017a00da806d00348019500c8806304380c3806cc036401b100d802c12c05726f3c1af09e54c1ae00b7066e2406,0x2a0e6807300396132b5d8]) (by decide+kernel)
def s11d7_3:=s11s 32 [0x810423a5f825bbfdac9d17e7992f600cfdef0853f7bde0b00011020844c80820d200411e82570b808f87ff1fae197477ddfae689f7170efa150bf]
set_option maxHeartbeats 0 in
theorem s11l7_3:s11L7 s11d7_3:=s11g7 (s11h 265 462 [0x4ef32136499bd623c1945393cb8242328d938562d25d15ca2ec69c9085952a4a1392e3424a554a43e91c98b0bbc5fcf2bc3e3c5207af4a74feaa0cd6453cfc7905eefc139da73ed3b4efeb7aa64731c05c4843515c6f05f365f9c521a89a2f8de4d199a14c99042fed1a988cd64592a5c8d9a279aca7ed3b53f446c12d989f5e,0x1b8be3672d0c2ecdc6c799dfb4013d483f3885e2b957708f5caf5739a6673921713d93c098ac473aa5422f8bc9f32296e727e431adc4e9e8a371793f208861097276275974872ebd39f4c97d2421be9c955e92dde724256664b7739e4e4f41e99339370b8b7733ef392d4c]) (by decide+kernel)
def s11d7_4:=s11s 32 [0x1012821a8a90074411d080741434408210a226404998ffd2b27ac11f780440821132025ff43cbd805158fef07de11f86c87ef60fc01dd9167f]
set_option maxHeartbeats 0 in
theorem s11l7_4:s11L7 s11d7_4:=s11g7 (s11h 236 568 [0x4e9b716a5b664a4e92dbde23418123268c92cb84923696289c5a14d43f2aae48f9c5df0d39230a561a957697bf82c59b89a4d7873ee46c330230c989c59095370e4e96e4e44aab0283cc72e49d532ca47e2c985358198eb6757985bb531fabeff487e6d17bfc398f39c909d258fc4a17882a7b91c8f27985b78b0958313e2f67,0x274f255308cd89363129389ed33524f6a7cc46718918ddef4e675ef5bd00a78fc88845399d63fefe4ebefe421755b8c65dac98ff1799aed3e9751497df1687245d74c4caa229208a28dde6]) (by decide+kernel)
def s11d7_5:=s11s 32 [0x548011020842889901266ac9022203c088eb23419e82d3591a095ac9fb047de011020844c8097f59b2f5df13f1d00cc80b9101a202c113bf]
set_option maxHeartbeats 0 in
theorem s11l7_5:s11L7 s11d7_5:=s11g7 (s11h 263 662 [0x2812e40d2794e96449fad83c52a291748747a5ed4d32f0f56dd4ccbdb353dffbd895eecef9a65fe2de2f2ffda25b787ed47b079e9e52c8c6c9c77d8299783abe8bb053f796a5e188c21cba2c6657865f72341b15127c78ba1a948564a7a13a6663a69f8ffbd8e44fe2d5079df26f0af7cccfaa64731f3af4dcb1fe6d89389f5e,0x3c53abae8dc9c8056629b1641d133571928a7ea6d5c29c89d92b8834dd02ed93ff38a6a55e05cc9cecaac9c482eebc89ce4e2394b4be65db69964fbe2e9327eb664d4e3b38b415b968f09092f9b95a32e496ac5675eceb2dc9f04bc40d1670a3853b0f3ee787ab3]) (by decide+kernel)
def s11d7_6:=s11s 32 [0x20e8c17ea91fb8042c82012353105ad02448104ba15380ed0ae63f0a94f8041080857d0e4440984b50bbe3f1954f805f995a7c4202111425d070e08e40dabf]
set_option maxHeartbeats 0 in
theorem s11l7_6:s11L7 s11d7_6:=s11g7 (s11h 404 757 [0xebd17c9ce91ccbbc5f9092d296a55e9c338b85cd9990feb7d00c0d7fc6282dd9f7c3a125bf567ab7d4d06baa59752e4ab54216a55aad63e7e39f38c0cd7c83d2571af4cd5a5f57a3dfab9b359aa8283e7d436335c91852c946caca87e5199250bc25e573e9931619e1e2dc484adbca5f35e1171c7f92b5d22f61e99f7c399ac7,0xefe1f4f3ab25ef73580cc9d95e6fa60d528259498d506a2e3f0f5d283d25667372d24a327f5638bb7f0f909c5f6ffd35f197faa1e607a4bdefa64be901e2f600946db498279d57065332c9a339267087825ad3d6a4a580a76de32d4fbaf4bccd3bebf66cccab9066887425161afcac58d3b29e34d21257ef95dcf8c35db63b62,0x487652adcdd8792f3086eeebcc057b2e4653bad7f3aeffec3f461bb896c26ff25ac84a67df66de4c862249d519765f6b8c9c52be80b4c5352fa6664be0fc4323d59941f73b5a99411ac2f84ac865d330c2e92952fe6ba4212489254ca3e90e5b8a94af25253fac8565a9baf4e6ec3]) (by decide+kernel)
def s11d7_7:=s11s 32 [0xb1f87187de504091f805b9641051205409c8b408dc182004c83b63b00406ec048502a4123808a651c0452e8e0209947011c46890247014e7f]
set_option maxHeartbeats 0 in
theorem s11l7_7:s11L7 s11d7_7:=s11g7 (s11h 485 107 [0xef8077a03bc01b100f1806c003ab01c987f037f01e280df415b0f10078603c2014280f040780034e01a380ce80666022c00bc804ec7070615f50e1b202c9f0efc2bedc3877637f877c03bd01de0cf7f0eec077403b91bfc3b101d500e5c072c038204f875403b7157f037301b182d5e4f869a0339016d80ed804560178009d0e,0x40117005ec027a39de61af80f1c7b0efc6ff570eb01750a1807be2a1ef00f74661ee00f6c07b403c801dd00ed007b203d801eb80f5807aa036f01af80c885618600f5007a603d201e8802c4470f40079e02e60133008b403d4017a00b7028278010b1dc2dd43ce01e68cc3cc01e380ee4079603ca1ec3c91bf879203c801e380,0x77603e1af80f2406da036c01f680ec0075e03ec016e80fac07d403b501d980e141bc37601ba80d9807720323018680b9c04ce022f00f5805f002de013e00860ef1570fa4489987c3c8152c3e80ae1f380a1c07cc03e501f200f8c07c403e101f000f20078e37f876403ac01cc80e6007082440dd006ca0aae1a780d200676033,0x5143d8c0a11d7785d21826900f6005f854a1d100e8407fc03fd01fe00fec07f42ad0fa807b43d87f203f801fb80fd80740039f0587ea25c0fd055b50f90079603873c03f301f90ab65c687c603ca01c3f101f800e744b9569beff9cff87dc0387c403e101f000f24077603ad01cd085339b86a0033c0118005f4027e3b30efc0,0xa3075ff77c5dff1048159debc40605880203d80537104408202ffdff1038081a040c020586102808121d960c08eacff881003e2038f62028287520b6c400020383ff50f6007c4060202810100806028a020100ba804d401ed00c002f577f0ee8077203e1af80efc0752025b0144802a8065a1de2f960bf8ea88020400150ffc0,0x2168ceb10b0084a042b0215010a408500186021380bb415b01e8084c03a905882c042500c28a88483388460bd106c08342a20a80f5808443388423a0c20e0fb807c420020c8a88280b0e21002cdc3ee15107c083c041d1997587ac041c01f106c08340419020c0105c051a02ec052c1830df082c0415020a06104c051a2aef0,0x1ffad4b10c80738043402198a961c3010c8073803860218810c00328042f0119057832601921506505442e]) (by decide+kernel)
def s11d7_8:=s11s 32 [0x5902ed3147c40f4089438217e51a377412140a9410721032a8d2c40f542481428c1152004fc7f7f620b23413a840282864202d50a9002fc43a7b]
set_option maxHeartbeats 0 in
theorem s11l7_8:s11L7 s11d7_8:=s11g7 (s11h 304 1077 [0xebd35e761fe0fc5cd5b3cd7498bbeab75852eed07e2d4e441cb5e36d673bd56644ee49124dd3269b950a2b99672bcb52f4eb92aab17776e52ff7ef69a5f3d48126a847794d822cdd77cbc95dfa4eaa5d9baae06a6befcf934a9a658fa7e0a31dd9310e04bbd52ec7dddaf1127dfc966bd5af7e45357e578757d7259388b25359,0xe42f5544ba5cecb592f564842d0ec8f10648425052ac9794fd29e159eb205ac24ffe55afcfaa1f23977886f652e9d7f009128bc374051b882636a3fa87ad8e9de7d9d5faeec958daf3107a87e44a1b1eaf07af8f8442a31d1e13bd37d2561a9622c5907eef3e0e412ce4f9f8aa79aef62abc65c1f9dfb573e976c143ff8a8387,0x872bcda94083fdfb99ef2daa8bfa97c83f2c328194da4ba3c540ab495a68b9fd7aa9f6287efeb3d3769e151daee1aab9d4a235ab78494ccbd52f543a892a8]) (by decide+kernel)
def s11d7_9:=s11s 32 [0xfad0a41d9410d00bf69fe8e3f80fcb75fb0c005984d31f85497ccac80203a40f881d07de206c152002c9032205c053cb23548b20cf8304548013f207f]
set_option maxHeartbeats 0 in
theorem s11l7_9:s11L7 s11d7_9:=s11g7 (s11h 379 1113 [0x90e33b787526da43a1090c048507a090828cceb9d55ceb553a5265d53397465195f8906848301f12083587623b5262408120055e847f1102cf582ac537de26dbca9d49b43b967f1e9de9aaf55f7d64bbd498046346b45df23788fc15c6d99bc4781d5727d08fa047c023d8611e87b7a156abbf423c8e7d6d87cb11dc08e609fe,0xa40d128c09440667a12840940049f0587d552b0b5bd2a49093c0ba81093a1b12700936049a024c81260092e0496024a01254265d75c761c9fa9e4bd89280bccf245892604921be2124461c89fdf56fcabbe2c3d6751240091e2bceb1238091a0489052c488198918048b02450a89122a2448122055adaab9ce8a9d4e947e67a8,0xaa6556aa9d170a5a32de500761db44bf1ee6645c3cb72425f06da25e8199884bc025d8e7a796774da26c4ba025a0e7897204b80ec4b70d4c4b60d896a0cd4254812785229849f154212d008f43067c3854712cc096404b1025806895e04ae0256812b0095604aa0ca50867238952084a902508128043e84a8025381298094a04,0xc946fa13406b899e23896804a1025007853ca84ce0b421334099804cb10ea1328099204c80263812782762c231948e04982d750d46a9a24e3a7813c8a6455624f84ad156f09dda5c90a565ee885ddc5098c2a9f48a6131409881d898604c209fb1304098018c32d262b5d44425e0a453094204a00b426813c29e550ea8794ca,0x2728139009c604e202708138009be04de026e8137009b604da026c8135c09b004d7024a84e2478122c09ac04d5026a0134c09a404d1024284517c9d]) (by decide+kernel)
def s11d7_10:=s11s 32 [0x206c11aa0c10c947e20e8c152de084001a81ff868c74fe002351df6fef7c32fdf7890afdf7854afdfb883afc6549fb80608d04408742440062fc53d]
set_option maxHeartbeats 0 in
theorem s11l7_10:s11L7 s11d7_10:=s11g7 (s11h 444 1254 [0x4c724b544ab2169e9de6df1fa8b36501ce3a5746ab07432d3101c63abe787cfc44526fa79fd9f57d2ba2e29938a429234c2dacaba5146b24ca727a5a02e9101c42404dfae457f155f4baaad1b5decb5512d48f43f1a2c8d071b29d9566b3c4dcc9490e5c982669c613a8b4460a3812b69715dafd38a9d55b0ae65632e8792799,0x9a49becd854da4886a2b95c99cfe815bd56d126d24ce7c9885ae634e2f0aae4785f00460396561ba1c99d51674928a61f089e464a32921899b4cea7c1406a285312a1d548adb5922d896d8811500720eaf3e6cb3f11ecb92844a2ce1f501284b80e81d3335f4cc88cef99cc52f498a29b48f94b8a6212e49846322c9328caf2c,0x4212a8f43f1942a120298a4d3297264d535cef3e4fb23c45bb96e2ab03ac700f3fa4ae46ba4693469bec203a873ebe6f3cdc3b1345d1ac6d24fb48c2611342a349132ccd38c2f79e25d0b6b4df5901d203f3cd45b2b6fb36114692273c39b85ad8552673db9d0d5864e23b2f8adf3b210fcf3515cad85522379eec3f3e454b55,0x6beaed6341fd7a5298b4c624f785207982fc48dc0f2007880e6e1bb316932d3ea0798ddd713e8be7c8d0e61cbad6251e07db2b1e8bdbd11eb7144d24f2c721117bc26c0f005bbf6e425f92a083fd9b8e8b94702385486aa245ef0a40ee1defa5703b401d818df4c6a4fa81dc2a04a39d7a3f73d04ad8c53620d895be92100230,0x14d44276]) (by decide+kernel)
def s11d7_11:=s11s 24 [0x4e30d0fb890a4148fc2a44853e6f21a1810a945c909de13b426485c71f8548caa7d3ac2749fc1387ec3244128fc48502a582be08c273bf]
set_option maxHeartbeats 0 in
theorem s11l7_11:s11L7 s11d7_11:=s11g7 (s11h 103 1340 [0x6103975eada6a0b192aca3952b69b207e8b7a80e75a81fa1b5cf91ce7ab6ab38d2ba9b2acae5515b5207d8e681f42b56e3e07d8681f22bc9e7540f809e1b9988b0a65ebf8d4acdd45975e94b0b009445aba64d55c821aa8b8a1481ec380f515d9d0bc0f60d008c67afe6e75e]) (by decide+kernel)
def s11_d_7:=(((s11d7_0++(s11d7_1++s11d7_2))++(s11d7_3++(s11d7_4++s11d7_5)))++((s11d7_6++(s11d7_7++s11d7_8))++(s11d7_9++(s11d7_10++s11d7_11))))
theorem s11_l_7:s11L7 s11_d_7:=(LA (LA (LA s11l7_0 (LA s11l7_1 s11l7_2)) (LA s11l7_3 (LA s11l7_4 s11l7_5))) (LA (LA s11l7_6 (LA s11l7_7 s11l7_8)) (LA s11l7_9 (LA s11l7_10 s11l7_11))))
def s11_x_7:=toC256 s11_d_7
def s11_d_8:=s11s 32 [0x24202a408381950c02a0007e0656101c16080080e814098021980af8111158361d01e0c804185c2a09014030223f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11_l_8:LevelN true s11_T 8 s11_d_8:=levelStep_fast (nx:=s11_x_7) (s11h 601 53 [0x3fc1cc45d1f93f92f85f9ad09d9d29cfb977d28ff17d5e8f31e43fe2e4a753f675666406879c63989161be44ae90f3efa48ce92fa6b31fb3e99998ef63bf4cd7a04be769cfb92e66bd1ddf23f3333332d9997b3ab3325c72522c769cfb992fab31e666663f23f25f38d793e9ac9731fa666666666664b9999999ac74e64b9ac7,0xba3f4695e6b9d610889345622e11888cf47923cd57a64b9fd0a651fab9f4bc9df94c8e95d59518fc5cb791e5c9961068a1459c8ba63f57a666666664ea5362521f8be4493674980ba3f5799a10888545dbe50a31d3beb25998fa47eaa3f32ecc2558fca671498e71652aeaf4a3e1f9df23f25f57a3ccccf8a58f23d9efee9ee7,0x3591f1a4e992659c673fcce990ffa63f79844a2291368a745422d918c8dd46f22cf7481a97d9f9af3b0e522a95e8fc59e690d53aa34b4818b0b431563f497cd8fd59a14110c6127c2a51a29175c1fabcfe496e26e1c82ff47e99c339421912089f457231d1a690d5c8ff17d1fabd33332b2717d320342232e3e2ba3990a749d0,0x3534974701e81211344f094eccb7f2e49326a41a27d23e5cae8edaa8689c4912cb508f4a222f8c4ec1205755045d1f90c9a93ab28f938938fc5d53a52e26a1b8fa549ba1068b2468241523e9395c1d725c5b8988667779354ffa3ce6ba37936579f21348bc47f2461264a6bd1f8b947e6666640494119e12913fa6fceaf1687e,0x20948a62a9861149aafa3e828a7665dc9]) s11_cfg s11_l_7 rfl (by decide+kernel)
def s11_x_8:=toC256 s11_d_8
def s11_d_9:=s11s 1 [0xff]
theorem s11_l_9:LevelN true s11_T 9 s11_d_9:=levelStep_fast (nx:=s11_x_8) (s11h 18 53 [0x3a6666666651fe999999]) s11_cfg s11_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 10:=lowSearch s11_B s11_l_9 (by decide+kernel)

def s12_T:Nat:=0x89ac89ac89ac89ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0xf000f000f000f00,3,[0,1],true):=mkSlice (w:=8) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xff00ff00ff00ff,3,[0,1,2],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x3333333333333333,5,[0,2,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0xf000f000f000f00,3,[0,1],true),(0xff00ff00ff00ff,3,[0,1,2],false),(0x3333333333333333,5,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
def s12_C:=uC [0x21e10480c2344010184010310620620e40c20c8188110308220610240c0384150188210310020620a40c404818819030060080080013]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[2,3,5,7,8,11,15],[0,1,4,6,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80,0x100,0x800,0x8000]
def s12_QM:List Nat:=[1,2,16,64,0x200,0x400,0x1000,0x2000,0x4000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 19 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (57,7) else (55,7)) else (bif bt v 6 then (53,7) else (50,7))) else (bif bt v 5 then (62,6) else (60,6))) else (bif bt v 4 then (bif bt v 5 then (58,6) else (51,6)) else (bif bt v 5 then (24,6) else (23,6)))) else (bif bt v 3 then (bif bt v 4 then (22,5) else (6,5)) else (bif bt v 4 then (5,5) else (4,5)))) else (bif bt v 2 then (65542,3) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (65536,3)) else (65544,2)))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 13 [0x40966267314204e2f8410a6192da2c1067963e0c2566264294523459c839c7254294b551d65cf]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 19 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
def s12_x_3:=toC256 s12_d_3
abbrev s12L4:=LevelN true s12_T 4
theorem s12g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 3 19 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_x_3 Wp hs=true):s12L4 Wp:=levelStep_fast (nx:=s12_x_3) hs s12_cfg s12_l_3 rfl h
def s12d4_0:=s12s 32 [0x12ab6f0121c67c20d760ac7c8f579fa83611f085700b8b1f1d3547e92b8cfa74b1cc12e987d50c5020a3e6052ea548f97585ea3cc16aa5c0052a7bdc39c7c50c2951e1ce610c03ad0015e61e848875a5cc04aa6fa052a3cc08ebb]
set_option maxHeartbeats 0 in
theorem s12l4_0:s12L4 s12d4_0:=s12g4 (s12h 8 19 [0x1874267290]) (by decide+kernel)
def s12d4_1:=s12s 26 [0x1231f0c5214f42047ded14593cb5c41685e3078e1f01398efa8a2bce65805182a458f9301312e54a8f0459575a62e92d8f867964f36d1f0419eae2ba060df]
set_option maxHeartbeats 0 in
theorem s12l4_1:s12L4 s12d4_1:=s12g4 (s12h 21 25 [0x70244c96b8c81c24a5c24b2044cf80e]) (by decide+kernel)
def s12_d_4:=(s12d4_0++s12d4_1)
theorem s12_l_4:s12L4 s12_d_4:=(LA s12l4_0 s12l4_1)
def s12_x_4:=toC256 s12_d_4
abbrev s12L5:=LevelN true s12_T 5
theorem s12g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 4 19 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_x_4 Wp hs=true):s12L5 Wp:=levelStep_fast (nx:=s12_x_4) hs s12_cfg s12_l_4 rfl h
def s12d5_0:=s12s 32 [0x2117d83e0992b8428783df7600b041afbbc8f4f92b8f11f03be3e015cb2f825cae162046c18200308d175a05ea0a198470c052a38603ad1a0914ac9d0c3f]
set_option maxHeartbeats 0 in
theorem s12l5_0:s12L5 s12d5_0:=s12g5 (s12h 45 19 [0x50dc1ca0067c640ddc3b2219c1cc0d99866c8f052b9c69def6c838]) (by decide+kernel)
def s12d5_1:=s12s 32 [0x1c742cc7d82002c9ed5240dd2c8d0cf96409d0e0209946a72faa4006e08b2db5310244127cb2084f05591a0cfac8d04ad640b9023a3fd0b27d63f797]
set_option maxHeartbeats 0 in
theorem s12l5_1:s12L5 s12d5_1:=s12g5 (s12h 67 19 [0x2f5809080474015242b011900528028401ea9808a802940182009d4c60222580868042401fab20212bd6020a01011f3807eafdc026401ea3ffb11c70095411c7bbf00ed6ffc0384bdf3efc0364bdf00d12e7c600aad3623]) (by decide+kernel)
def s12d5_2:=s12s 5 [0x3ef50087dfa29f]
set_option maxHeartbeats 0 in
theorem s12l5_2:s12L5 s12d5_2:=s12g5 (s12h 13 73 [0x43545c668902919302a7a96e]) (by decide+kernel)
def s12_d_5:=(s12d5_0++(s12d5_1++s12d5_2))
theorem s12_l_5:s12L5 s12_d_5:=(LA s12l5_0 (LA s12l5_1 s12l5_2))
def s12_x_5:=toC256 s12_d_5
def s12_d_6:=s12s 18 [0x60150003f02c04028010ac1b0e80f064020c2e15028061f]
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nx:=s12_x_5) (s12h 74 19 [0x39935bdf2c693b85246e1655b2b8c24299a8eaaac70b6e2ce0149bdc4ddc27aee95a0cddc0066868007ee00cdde0000]) s12_cfg s12_l_5 rfl (by decide+kernel)
def s12_x_6:=toC256 s12_d_6
def s12_d_7:=s12s 1 [0x7f]
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nx:=s12_x_6) (s12h 9 19 [0]) s12_cfg s12_l_6 rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 8:=lowSearch s12_B s12_l_7 (by decide+kernel)

def s13_T:Nat:=0x9a9a9a9a9a9a9a9a
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[1,3,4,7],[0,2,5,6])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[2,8,16,0x80]
def s13_QM:List Nat:=[1,4,32,64]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 15 16 0x1111 0xffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in3 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [63]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 4:=lowSearch s13_B s13_l_3 (by decide+kernel)

def s14_T:Nat:=0x2c2c2c2c2c2c2c2c
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s14_B s2_B s2_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[2,3,5],[0,1,4,6,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[4,8,32]
def s14_QM:List Nat:=[1,2,16,64,0x80]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 31 32 0x421 0x7fff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [63]
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nx:=[]) (s14h 0 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 4:=lowSearch s14_B s14_l_3 (by decide+kernel)

def s15_T:Nat:=0x99bc99bc99bc99bc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x55005500550055,3,[1,2],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,3,[0,1],true):=mkSlice (w:=8) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,4,[1,0,3],false):=mkSlice (w:=0) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x55005500550055,3,[1,2],false),(0xff00ff00ff00ff00,3,[0,1],true),(0x505050505050505,3,[1,3],false),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0xf0f0f0f0f0f0f0f,4,[1,0,3],false),(0xf000f000f000f000,3,[0,1],true)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
def s15_C:=uC [0x18028040060080080007]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[2,3,4,5,7,8,11,12,15],[0,1,6,9,10,13,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def s15_QM:List Nat:=[1,2,64,0x200,0x400,0x2000,0x4000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 7 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65541,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 4 [0x2a000bc8061f]
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nx:=[]) (s15h 0 7 [0]) s15_cfg (LevelN_nil true s15_T 4) rfl (by decide+kernel)
def s15_x_5:=toC256 s15_d_5
def s15_d_6:=s15s 1 [0x7f]
theorem s15_l_6:LevelN true s15_T 6 s15_d_6:=levelStep_fast (nx:=s15_x_5) (s15h 4 7 [0x911]) s15_cfg s15_l_5 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 7:=lowSearch s15_B s15_l_6 (by decide+kernel)

def s16_T:Nat:=0x6a6a6a6a6a6a6a6a
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,3,5,6],[0,2,4,7])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,32,64]
def s16_QM:List Nat:=[1,4,16,0x80]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 15 16 0x1111 0xffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in3 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [63]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 1 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x3e3e3e3e3e3e3e3e
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[1,2,3,4,5],[0,6,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,16,32]
def s17_QM:List Nat:=[1,64,0x80]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 7 8 0x1249 0x7fff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in3 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [63]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide+kernel)

def s18_T:Nat:=0x6e6e6e6e6e6e6e6e
def s18_R:List Nat:=[0,1,2]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,2,3,5,6],[0,4,7])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,4,8,32,64]
def s18_QM:List Nat:=[1,16,0x80]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 7 8 0x1249 0x7fff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in3 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [63]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x3cec3cec3cec3cec
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s19_B s2_B s2_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
def s19_C:=uC [0x60080080004]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s19_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 4 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_5:=s19s 1 [0x7f]
theorem s19_l_5:LevelN true s19_T 5 s19_d_5:=levelStep_fast (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 4) rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 6:=lowSearch s19_B s19_l_5 (by decide+kernel)

def s20_T:Nat:=0x8bf08bf08bf08bf0
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s20_B s1_B s1_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x5555555555555555,4,[2,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
def s20_C:=uC [0x60080080004]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s20_QM:List Nat:=[1,2,4,8,0x400,0x1000,0x2000,0x4000]
def s20_C16:=toC16 s20_t.cuts
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 0xff 0x100 0x101010101010101 0xffffffffffffffff s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_4:=s20s 3 [0xc07e3e59b]
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
def s20_d_5:=s20s 1 [0x7f]
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nx:=s20_x_4) (s20h 2 4 [1]) s20_cfg s20_l_4 rfl (by decide+kernel)
theorem s20_L:LowN true s20_R s20_T 6:=lowSearch s20_B s20_l_5 (by decide+kernel)

def s21_T:Nat:=0x83878bf083878bf0
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x44004400440044,3,[2,4],false):=mkSlice (w:=2) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xc0c0c0c0c0c0c0c,5,[0,3,4],false):=mkSlice (w:=2) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xcc000000cc0000,3,[0,2],true):=mkSlice (w:=18) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_4:SliceProp true s21_R s21_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_5:SliceProp true s21_R s21_T (0xffff0000ffff,6,[0,1,2,3],false):=mkSlice (w:=0) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_6:SliceProp true s21_R s21_T (0xff000000ff0000,4,[2,0,1],true):=mkSlice (w:=16) s21_B s16_B s16_L (by decide+kernel)
theorem s21_s_7:SliceProp true s21_R s21_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_8:SliceProp true s21_R s21_T (0xffff0000ffff0000,6,[3,2,1,0],true):=mkSlice (w:=16) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_9:SliceProp true s21_R s21_T (0x5555555555555555,6,[4,1,2,3],false):=mkSlice (w:=0) s21_B s10_B s10_L (by decide+kernel)
theorem s21_s_10:SliceProp true s21_R s21_T (0xaa000000aa0000,3,[1,2],true):=mkSlice (w:=17) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_11:SliceProp true s21_R s21_T (0x222200002222,3,[2,3],false):=mkSlice (w:=1) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_12:SliceProp true s21_R s21_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_13:SliceProp true s21_R s21_T (0xcc00cc00cc00cc,4,[2,0,4],false):=mkSlice (w:=2) s21_B s13_B s13_L (by decide+kernel)
theorem s21_s_14:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s21_B s15_B s15_L (by decide+kernel)
theorem s21_s_15:SliceProp true s21_R s21_T (0x555500005555,4,[2,1,3],false):=mkSlice (w:=0) s21_B s9_B s9_L (by decide+kernel)
theorem s21_s_16:SliceProp true s21_R s21_T (0xaaaa0000aaaa,4,[1,2,3],false):=mkSlice (w:=1) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_17:SliceProp true s21_R s21_T (0xcccccccccccccccc,8,[0,2,3,4],false):=mkSlice (w:=2) s21_B s12_B s12_L (by decide+kernel)
theorem s21_s_18:SliceProp true s21_R s21_T (0x111100001111,3,[2,3],false):=mkSlice (w:=0) s21_B s2_B s2_L (by decide+kernel)
theorem s21_s_19:SliceProp true s21_R s21_T (0xff000000ff00,3,[2,1,0],true):=mkSlice (w:=8) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_20:SliceProp true s21_R s21_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s21_B s8_B s8_L (by decide+kernel)
theorem s21_s_21:SliceProp true s21_R s21_T (0xa0a0a0a0a0a0a0a,3,[3,4,1],false):=mkSlice (w:=1) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_22:SliceProp true s21_R s21_T (0xaa00aa00aa00aa,4,[2,1,4],false):=mkSlice (w:=1) s21_B s13_B s13_L (by decide+kernel)
theorem s21_s_23:SliceProp true s21_R s21_T (0x1111111111111111,4,[3,4,2],false):=mkSlice (w:=0) s21_B s8_B s8_L (by decide+kernel)
theorem s21_s_24:SliceProp true s21_R s21_T (0x505050505050505,3,[4,3,1],false):=mkSlice (w:=0) s21_B s6_B s6_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x44004400440044,3,[2,4],false),(0xc0c0c0c0c0c0c0c,5,[0,3,4],false),(0xcc000000cc0000,3,[0,2],true),(0xaa000000aa000000,3,[1,2],true),(0xff000000ff000000,4,[1,2,0],true),(0xffff0000ffff,6,[0,1,2,3],false),(0xff000000ff0000,4,[2,0,1],true),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xffff0000ffff0000,6,[3,2,1,0],true),(0x5555555555555555,6,[4,1,2,3],false),(0xaa000000aa0000,3,[1,2],true),(0x222200002222,3,[2,3],false),(0x22002200220022,3,[2,4],false),(0xcc00cc00cc00cc,4,[2,0,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x555500005555,4,[2,1,3],false),(0xaaaa0000aaaa,4,[1,2,3],false),(0xcccccccccccccccc,8,[0,2,3,4],false),(0x111100001111,3,[2,3],false),(0xff000000ff00,3,[2,1,0],true),(0x2222222222222222,4,[3,4,2],false),(0xa0a0a0a0a0a0a0a,3,[3,4,1],false),(0xaa00aa00aa00aa,4,[2,1,4],false),(0x1111111111111111,4,[3,4,2],false),(0x505050505050505,3,[4,3,1],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
 · exact s21_s_4
 · exact s21_s_5
 · exact s21_s_6
 · exact s21_s_7
 · exact s21_s_8
 · exact s21_s_9
 · exact s21_s_10
 · exact s21_s_11
 · exact s21_s_12
 · exact s21_s_13
 · exact s21_s_14
 · exact s21_s_15
 · exact s21_s_16
 · exact s21_s_17
 · exact s21_s_18
 · exact s21_s_19
 · exact s21_s_20
 · exact s21_s_21
 · exact s21_s_22
 · exact s21_s_23
 · exact s21_s_24
def s21_C:=uC [0x6062c8281702c3124380406250881102a20a314844628870c01111822222004442088888111118918742231220a84461c888c2911188222124312844244621088c591102820e444244629088888c3a11105222314444444601088130243124444148081001e0380680c0160280480800e018028040060080080033]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[4,5,6,7,8,9,11,15,16,17,18,23,24,25,31],[0,1,2,3,10,12,13,14,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x40000,0x800000,0x1000000,0x2000000,0x80000000]
def s21_QM:List Nat:=[1,2,4,8,0x400,0x1000,0x2000,0x4000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 51 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65544,4) else (14,4)) else (bif bt v 3 then (9,4) else (5,4))) else (bif bt v 2 then (bif bt v 3 then (3,4) else (1,4)) else (65541,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (8,3)) else (65542,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_5:=s21s 1 [0x16f2df4f]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=[]) (s21h 0 51 [0]) s21_cfg (LevelN_nil true s21_T 4) rfl (by decide+kernel)
def s21_x_5:=toC256 s21_d_5
def s21_d_6:=s21s 21 [0x17fc4851f83d240b83b4fe0e48e4e0dd7306a0f8b7883b1e9dac1178b7883a9e013bd5e16e3783342df578b792ea3cb7c7e70ed6bfa3b40b08348311f8023d57c17bf]
theorem s21_l_6:LevelN true s21_T 6 s21_d_6:=levelStep_fast (nx:=s21_x_5) (s21h 13 51 [0x60523a883e270f804f80739]) s21_cfg s21_l_5 rfl (by decide+kernel)
def s21_x_6:=toC256 s21_d_6
abbrev s21L7:=LevelN true s21_T 7
theorem s21g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s21_T 6 51 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_x_6 Wp hs=true):s21L7 Wp:=levelStep_fast (nx:=s21_x_6) hs s21_cfg s21_l_6 rfl h
def s21d7_0:=s21s 32 [0x81a82deaf1073fb0549ba06a0b7abc41d7efdd81fc07e5bafd884501216014fc218841107e3f16f1114fbde4ba7ef79c3823903322100b7a278a00083423d04ae02df51080c0d0bf]
set_option maxHeartbeats 0 in
theorem s21l7_0:s21L7 s21d7_0:=s21g7 (s21h 81 51 [0x72e6a716a3b1112a2ae00b90e88f2aca4c6c449c0c4e244f0d9308efd206368693688666b82c76d60a8d62bcbca887395cd28e04d67442014e3]) (by decide+kernel)
def s21d7_1:=s21s 20 [0x9c63f12140d4faff840b3f3933b84f1e8b7854a7cde47e2de20e9f4ef09da21344258849108e3f4f11214fbde9d67ef7a74bf]
set_option maxHeartbeats 0 in
theorem s21l7_1:s21L7 s21d7_1:=s21g7 (s21h 49 64 [0x37a015396ad140080fc6a280283d4021050f4e27c59536a40d8184bc1d0c0622741d0c8a59386d0]) (by decide+kernel)
def s21_d_7:=(s21d7_0++s21d7_1)
theorem s21_l_7:s21L7 s21_d_7:=(LA s21l7_0 s21l7_1)
def s21_x_7:=toC256 s21_d_7
def s21_d_8:=s21s 18 [0x90840d02de02a4083885109e20654300a8001f830081110d81e01062a3f]
set_option maxHeartbeats 0 in
theorem s21_l_8:LevelN true s21_T 8 s21_d_8:=levelStep_fast (nx:=s21_x_7) (s21h 214 51 [0x54bc5c34f1f5a3c1b213164564e32b652173f36dce70fcc7a489389a2fa745b9eafb7de6a814856c3ab3a6b60ffe110cb7df2402854aa01a8a486ae042a5a8f7b4d372dd1ef02c413e05591af6448432219e792c1e16f9411f8fbcd978f5b8fbfca16b47069301a7c5cb6a2c1a0b82a1a7c50bca8ce0ca4835ee40b6a64a1afb,0x9f388c0202f95c4ba496e79120b0ecdc81ae9a5ba1199ca8488]) s21_cfg s21_l_7 rfl (by decide+kernel)
def s21_x_8:=toC256 s21_d_8
def s21_d_9:=s21s 1 [0xff]
theorem s21_l_9:LevelN true s21_T 9 s21_d_9:=levelStep_fast (nx:=s21_x_8) (s21h 12 51 [0x1bfffffffdf31]) s21_cfg s21_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L:LowN true s21_R s21_T 10:=lowSearch s21_B s21_l_9 (by decide+kernel)

def s22_T:Nat:=0x3da03da03da03da
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s22_B s2_B s2_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s22_B s2_B s2_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s22_B s1_B s1_L (by decide+kernel)
theorem s22_s_3:SliceProp true s22_R s22_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s22_B s9_B s9_L (by decide+kernel)
theorem s22_s_4:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s22_B s6_B s6_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x1111111111111111,3,[2,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
 · exact s22_s_3
 · exact s22_s_4
def s22_C:=uC [0x40060080080005]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16,64,0x80,0x100,0x200]
def s22_QM:List Nat:=[1,4,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 5 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (4,2)) else (65544,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 2 [0x2274cf413711d3e9]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 5 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
def s22_x_3:=toC256 s22_d_3
def s22_d_4:=s22s 10 [0x700044d913a1979ef411d592273e23a6de1fb06ca85f]
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nx:=s22_x_3) (s22h 2 5 [14]) s22_cfg s22_l_3 rfl (by decide+kernel)
def s22_x_4:=toC256 s22_d_4
def s22_d_5:=s22s 9 [0x5400028011f6c1fbd0320b9f]
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nx:=s22_x_4) (s22h 10 5 [0x2944]) s22_cfg s22_l_4 rfl (by decide+kernel)
def s22_x_5:=toC256 s22_d_5
def s22_d_6:=s22s 1 [0x7f]
theorem s22_l_6:LevelN true s22_T 6 s22_d_6:=levelStep_fast (nx:=s22_x_5) (s22h 5 5 [48]) s22_cfg s22_l_5 rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 7:=lowSearch s22_B s22_l_6 (by decide+kernel)

def s23_T:Nat:=0x7f007f007f007f0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s23_B s9_B s9_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400]
def s23_QM:List Nat:=[1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 1 [0x7f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 5:=lowSearch s23_B s23_l_4 (by decide+kernel)

def s24_T:Nat:=0xacfcacfcacfcacfc
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s24_B s6_B s6_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s24_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 63 64 0x41041041041041 0xfffffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [0x7f]
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 4:=lowSearch s24_B s24_l_3 (by decide+kernel)

def s25_T:Nat:=0x606060606060606
def s25_R:List Nat:=[0,1,2]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s25_B s2_B s2_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,2],[0,3,4,5,6,7])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,4]
def s25_QM:List Nat:=[1,8,16,32,64,0x80]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 63 64 65 0xfff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in3 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [63]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def s26_T:Nat:=0x1fb38c001fb38c
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xf000f000f000f0,5,[0,1,4],false):=mkSlice (w:=4) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s26_B s23_B s23_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0xcccc0000cccc,3,[3,2,0],true):=mkSlice (w:=2) s26_B s6_B s6_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xa0a00000a0a,3,[1,3],false):=mkSlice (w:=1) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0x101010101010101,3,[3,4],false):=mkSlice (w:=0) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xffff0000ffff,6,[0,2,3,1],false):=mkSlice (w:=0) s26_B s20_B s20_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,7,[0,3,1,4],false):=mkSlice (w:=4) s26_B s3_B s3_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xcccccccccccccccc,4,[4,3,2,0],true):=mkSlice (w:=2) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s26_B s22_B s22_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0x3030303030303030,4,[3,0,4],false):=mkSlice (w:=4) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_11:SliceProp true s26_R s26_T (0x8888888888888888,3,[4,3,2],true):=mkSlice (w:=3) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_12:SliceProp true s26_R s26_T (0x555500005555,4,[3,2,1],false):=mkSlice (w:=0) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_13:SliceProp true s26_R s26_T (0x50500000505,3,[1,3],false):=mkSlice (w:=0) s26_B s2_B s2_L (by decide+kernel)
theorem s26_s_14:SliceProp true s26_R s26_T (0x2222222222222222,4,[3,2,4],false):=mkSlice (w:=1) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_15:SliceProp true s26_R s26_T (0x505050505050505,4,[1,4,3],false):=mkSlice (w:=0) s26_B s8_B s8_L (by decide+kernel)
theorem s26_s_16:SliceProp true s26_R s26_T (0x5050505050505050,4,[3,4,1],false):=mkSlice (w:=4) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_17:SliceProp true s26_R s26_T (0x5555555555555555,6,[4,2,3,1],false):=mkSlice (w:=0) s26_B s10_B s10_L (by decide+kernel)
theorem s26_s_18:SliceProp true s26_R s26_T (0x55005500550055,3,[4,1,2],false):=mkSlice (w:=0) s26_B s6_B s6_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x202020202020202,3,[3,4],false),(0xf000f000f000f0,5,[0,1,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccc0000cccc,3,[3,2,0],true),(0xa0a00000a0a,3,[1,3],false),(0x101010101010101,3,[3,4],false),(0xffff0000ffff,6,[0,2,3,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,3,1,4],false),(0xcccccccccccccccc,4,[4,3,2,0],true),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x3030303030303030,4,[3,0,4],false),(0x8888888888888888,3,[4,3,2],true),(0x555500005555,4,[3,2,1],false),(0x50500000505,3,[1,3],false),(0x2222222222222222,4,[3,2,4],false),(0x505050505050505,4,[1,4,3],false),(0x5050505050505050,4,[3,4,1],false),(0x5555555555555555,6,[4,2,3,1],false),(0x55005500550055,3,[4,1,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
 · exact s26_s_9
 · exact s26_s_10
 · exact s26_s_11
 · exact s26_s_12
 · exact s26_s_13
 · exact s26_s_14
 · exact s26_s_15
 · exact s26_s_16
 · exact s26_s_17
 · exact s26_s_18
def s26_C:=uC [0x486208301102003c4486050480e01a3164180600910620220e4040380b014302424040c490700c0140200300420a404008001b]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[2,3,7,8,9,12,13,15,16,17,18,19,20],[0,1,4,5,6,10,11,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[4,8,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def s26_QM:List Nat:=[1,2,16,32,64,0x400,0x800,0x4000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16:=toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 27 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (27,5) else (6,5)) else (65544,4)) else (bif bt v 3 then (7,4) else (2,4))) else (bif bt v 2 then (65542,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (9,3) else (4,3)) else (65541,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [0x429bb]
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nx:=[]) (s26h 0 27 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl (by decide+kernel)
def s26_x_4:=toC256 s26_d_4
def s26_d_5:=s26s 4 [0x4f7605427a9c9a769e6b760340f7d]
theorem s26_l_5:LevelN true s26_T 5 s26_d_5:=levelStep_fast (nx:=s26_x_4) (s26h 2 27 [0xf9]) s26_cfg s26_l_4 rfl (by decide+kernel)
def s26_x_5:=toC256 s26_d_5
def s26_d_6:=s26s 17 [0x1a4f7460544f5216f39348590e198a07afda4f35bb019f4cc502ee15c42a84f51fb03a198887b]
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nx:=s26_x_5) (s26h 49 27 [0x2214950315c5872e00c5c0e4a870c0ce7e82f49e7900ccf3788acc824384b8]) s26_cfg s26_l_5 rfl (by decide+kernel)
def s26_x_6:=toC256 s26_d_6
def s26_d_7:=s26s 5 [0x2de181c198840043f]
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nx:=s26_x_6) (s26h 34 27 [0xbd8525368695b459455d8c6f627f484c52d4d97b74f]) s26_cfg s26_l_6 rfl (by decide+kernel)
def s26_x_7:=toC256 s26_d_7
def s26_d_8:=s26s 1 [0xff]
theorem s26_l_8:LevelN true s26_T 8 s26_d_8:=levelStep_fast (nx:=s26_x_7) (s26h 6 27 [0x17b7d28]) s26_cfg s26_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L:LowN true s26_R s26_T 9:=lowSearch s26_B s26_l_8 (by decide+kernel)

def s27_T:Nat:=0x12c012c012c012c
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xaa00aa00aa00aa,3,[1,2],false):=mkSlice (w:=1) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0x3333333333333333,5,[0,2,3],false):=mkSlice (w:=0) s27_B s0_B s0_L (by decide+kernel)
def s27_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0xaa00aa00aa00aa,3,[1,2],false),(0x3333333333333333,5,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
def s27_C:=uC [0x8e10140420e20c8084342090108210200c10540420640803841501040102082204202408418810839021052040080080010]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[2,3,5,8],[0,1,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[4,8,32,0x100]
def s27_QM:List Nat:=[1,2,16,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 16 0xfff 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65539,8) else (45,8)) else (53,7)) else (bif bt v 6 then (52,7) else (51,7))) else (bif bt v 5 then (bif bt v 6 then (50,7) else (47,7)) else (bif bt v 6 then (46,7) else (43,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (27,7) else (26,7)) else (bif bt v 6 then (19,7) else (17,7))) else (bif bt v 5 then (49,6) else (48,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (32,6) else (23,6)) else (bif bt v 5 then (18,6) else (16,6))) else (bif bt v 4 then (bif bt v 5 then (11,6) else (9,6)) else (bif bt v 5 then (7,6) else (6,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (5,5) else (4,5)) else (65536,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_2:=s27s 6 [0xa04b50938a05382bcf81303fa88ac5080a11053e]
theorem s27_l_2:LevelN true s27_T 2 s27_d_2:=levelStep_fast (nx:=[]) (s27h 0 16 [0]) s27_cfg (LevelN_nil true s27_T 1) rfl (by decide+kernel)
def s27_x_2:=toC256 s27_d_2
abbrev s27L3:=LevelN true s27_T 3
theorem s27g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 2 16 0xfff 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_x_2 Wp hs=true):s27L3 Wp:=levelStep_fast (nx:=s27_x_2) hs s27_cfg s27_l_2 rfl h
def s27d3_0:=s27s 32 [0x156b12ba0e2689683c0020813e442159c0b451c004021c9c088e9c45ac3311f11d4cd415d558611dac3269b0be3a16212a8ca8099387c48208146494e507c4c2ea3271a013941f42f00020af3e061607a9f222026d192414260f9185b46563400284c1f42f00081053e9]
set_option maxHeartbeats 0 in
theorem s27l3_0:s27L3 s27d3_0:=s27g3 (s27h 10 16 [0x7fa0d5cad172c]) (by decide+kernel)
def s27d3_1:=s27s 6 [0x81409b08b23fa17002026cf891caa11633]
set_option maxHeartbeats 0 in
theorem s27l3_1:s27L3 s27d3_1:=s27g3 (s27h 1 18 [2]) (by decide+kernel)
def s27_d_3:=(s27d3_0++s27d3_1)
theorem s27_l_3:s27L3 s27_d_3:=(LA s27l3_0 s27l3_1)
def s27_x_3:=toC256 s27_d_3
abbrev s27L4:=LevelN true s27_T 4
theorem s27g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 3 16 0xfff 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_x_3 Wp hs=true):s27L4 Wp:=levelStep_fast (nx:=s27_x_3) hs s27_cfg s27_l_3 rfl h
def s27d4_0:=s27s 32 [0x58106ae64e3e23a106bac120fcc2ea8f885be823e9da8b15ca7c7c256a24319d3951f103429e3260a747c41d858d64700057a3a132c38c24c9cd9000941f45c0020a8eac607ab0930285b2004183e9]
set_option maxHeartbeats 0 in
theorem s27l4_0:s27L4 s27d4_0:=s27g4 (s27h 39 16 [0x61c79160b7687064364df065dc7346e80be65b75d74715a0]) (by decide+kernel)
def s27d4_1:=s27s 32 [0x181c47d02d9c64e6384698a5021cb500711e116c5274e32732d630285a6c196a9a6f8df9801008f8bac713c96c1b68f820cf5715d03063e082556d76c1fe84d907f63fd0e23c108ebb]
set_option maxHeartbeats 0 in
theorem s27l4_1:s27L4 s27d4_1:=s27g4 (s27h 14 39 [0x776e99e47830e2f07832]) (by decide+kernel)
def s27d4_2:=s27s 32 [0x22121c809b4e8e2cad002c28fa48229d581ea97101569d241429710c169d58a92fa8b6b18142c708cb14a10395a01625c21d881c8e8a28b50014697b49be9d099388f58ae116f420559e92388f05a13a4a723cf1c13d]
set_option maxHeartbeats 0 in
theorem s27l4_2:s27L4 s27d4_2:=s27g4 (s27h 39 29 [0x5f9d3bf9ef6cfaf9c7eb57ac0295cc0285de3ce3cf393f9023af1e3cf5e408f9f3d3fa]) (by decide+kernel)
def s27d4_3:=s27s 7 [0x31482056a04080442429000205026dd]
set_option maxHeartbeats 0 in
theorem s27l4_3:s27L4 s27d4_3:=s27g4 (s27h 12 22 [0xfefa600f2bf00a9737e98058b9a]) (by decide+kernel)
def s27_d_4:=((s27d4_0++s27d4_1)++(s27d4_2++s27d4_3))
theorem s27_l_4:s27L4 s27_d_4:=(LA (LA s27l4_0 s27l4_1) (LA s27l4_2 s27l4_3))
def s27_x_4:=toC256 s27_d_4
abbrev s27L5:=LevelN true s27_T 5
theorem s27g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 4 16 0xfff 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_x_4 Wp hs=true):s27L5 Wp:=levelStep_fast (nx:=s27_x_4) hs s27_cfg s27_l_4 rfl h
def s27d5_0:=s27s 32 [0x108bbef61f0850f07beec0085fe8106ba4ae047c041fd4acba34202c47d82005d04b2236826e9593a285d1371f5480103ad06fd74418590eb1f0834a87a61439]
set_option maxHeartbeats 0 in
theorem s27l5_0:s27L5 s27d5_0:=s27g5 (s27h 46 16 [0xf26519321c788467679b3e47680a96b680cc1e60c3e85c7990471be]) (by decide+kernel)
def s27d5_1:=s27s 32 [0x5881ea84902857d827aa5f7bc021009080b54f8028af680104ca3808e23449272305f548fb805f10b7310244815640cf012a089c08e87404bf797]
set_option maxHeartbeats 0 in
theorem s27l5_1:s27L5 s27d5_1:=s27g5 (s27h 111 48 [0xc48b64c6a955d374891d795693352145f29485b64a4841094642c3c50680ddeb4e204e19fab926ac48b74dd4d01cdbc9c15d4d99372b729877765182517b30d938008c3c39322c040ab2989643be1c830]) (by decide+kernel)
def s27d5_2:=s27s 17 [0x140001a8341109005f7000a47000e5d7d8599f41309a63a00b27d20b1f]
set_option maxHeartbeats 0 in
theorem s27l5_2:s27L5 s27d5_2:=s27g5 (s27h 50 87 [0x2a19cda840645e80baa408e01d9407551c030ae601cd406f5fc02f28e01c9406e54c8901d14073501c9530181405b5dc038ae602e280e0a037a80dcb980d8a02faf601b5406c501ad406a50195405e5505816a]) (by decide+kernel)
def s27_d_5:=(s27d5_0++(s27d5_1++s27d5_2))
theorem s27_l_5:s27L5 s27_d_5:=(LA s27l5_0 (LA s27l5_1 s27l5_2))
def s27_x_5:=toC256 s27_d_5
def s27_d_6:=s27s 20 [0x18054000fc0b0100a0042b06c3a03c1900830b8543efd507dfa61f]
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nx:=s27_x_5) (s27h 83 16 [0x2a5a8cf63974a946639036546224912a4f94041b96d006e03b074a12c4a0002d3860ac2891ee01a9cdc0232b0e10ba00b0b00b0]) s27_cfg s27_l_5 rfl (by decide+kernel)
def s27_x_6:=toC256 s27_d_6
def s27_d_7:=s27s 1 [0x7f]
theorem s27_l_7:LevelN true s27_T 7 s27_d_7:=levelStep_fast (nx:=s27_x_6) (s27h 10 16 [0]) s27_cfg s27_l_6 rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 8:=lowSearch s27_B s27_l_7 (by decide+kernel)

def s28_T:Nat:=0xf37b0000f37b0
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,0,16)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xcccccccccccccccc,8,[0,4,2,3],false):=mkSlice (w:=2) s28_B s27_B s27_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xcccccccccccccccc,8,[0,4,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[4,5,7,8,9,10,12,13,16,17,18,19],[0,1,2,3,6,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[16,32,0x80,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000]
def s28_QM:List Nat:=[1,2,4,8,64,0x800,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in5 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_8:=s28s 1 [0xff]
theorem s28_l_8:LevelN true s28_T 8 s28_d_8:=levelStep_fast (nx:=[]) (s28h 0 1 [0]) s28_cfg (LevelN_nil true s28_T 7) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L:LowN true s28_R s28_T 9:=lowSearch s28_B s28_l_8 (by decide+kernel)

def s29_T:Nat:=0x3cfdada03cfdada
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,18,26),(4,0,16)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,7,[0,1,2,4],false):=mkSlice (w:=8) s29_B s22_B s22_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xff00ff00ff00ff00,7,[0,1,2,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,3,4,6,7,9,11,12,14,15,16,17,18,19,22,23,24,25],[0,2,5,8,10,13,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,16,64,0x80,0x200,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s29_QM:List Nat:=[1,4,32,0x100,0x400,0x2000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_7:=s29s 1 [0xff]
theorem s29_l_7:LevelN true s29_T 7 s29_d_7:=levelStep_fast (nx:=[]) (s29h 0 1 [0]) s29_cfg (LevelN_nil true s29_T 6) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 8:=lowSearch s29_B s29_l_7 (by decide+kernel)

def s30_T:Nat:=0x18fafafa18fafafa
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s30_B s4_B s4_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27,28],[0,2,8,10,16,18,24,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000]
def s30_QM:List Nat:=[1,4,0x100,0x400,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_6:=s30s 1 [0xff]
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nx:=[]) (s30h 0 1 [0]) s30_cfg (LevelN_nil true s30_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L:LowN true s30_R s30_T 7:=lowSearch s30_B s30_l_6 (by decide+kernel)

def s31_T:Nat:=0x88bfff0088bfff00
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,22,23),(1,20,22),(2,18,22),(3,0,8),(4,0,16)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s31_B s20_B s20_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,27,31],[0,1,2,3,4,5,6,7,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s31_C16:=toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_6:=s31s 1 [0xff]
theorem s31_l_6:LevelN true s31_T 6 s31_d_6:=levelStep_fast (nx:=[]) (s31h 0 1 [0]) s31_cfg (LevelN_nil true s31_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L:LowN true s31_R s31_T 7:=lowSearch s31_B s31_l_6 (by decide+kernel)

def s32_T:Nat:=0xacecacecacecacec
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
def s32_Z:List SliceD:=[]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=fun _ h=>by cases h
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s32_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s32_C16:=toC16 s32_t.cuts
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [0x7f]
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nx:=[]) (s32h 0 0 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl (by decide+kernel)
theorem s32_L:LowN true s32_R s32_T 4:=lowSearch s32_B s32_l_3 (by decide+kernel)

def s33_T:Nat:=0xaea0aea0aea0aea
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
def s33_Z:List SliceD:=[]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=fun _ h=>by cases h
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide+kernel)
def s33_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s33_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [0x7f]
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nx:=[]) (s33h 0 0 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 4:=lowSearch s33_B s33_l_3 (by decide+kernel)

def s34_T:Nat:=0x88f088f088f088f0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s34_B s1_B s1_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s34_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s34_C16:=toC16 s34_t.cuts
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s34_PM s34_QM s34_C16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [0x7f]
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl (by decide+kernel)
theorem s34_L:LowN true s34_R s34_T 4:=lowSearch s34_B s34_l_3 (by decide+kernel)

def s35_T:Nat:=0x88f0faf088f0faf0
def s35_R:List Nat:=[0,1,2,3,4]
def s35_E:List (Nat×Nat×Nat):=[(0,8,9),(1,25,27),(2,0,4),(3,1,9),(4,9,25)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s35_B s24_B s24_L (by decide+kernel)
theorem s35_s_1:SliceProp true s35_R s35_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s35_B s34_B s34_L (by decide+kernel)
theorem s35_s_2:SliceProp true s35_R s35_T (0x3333333333333333,4,[2,0,3,4],false):=mkSlice (w:=0) s35_B s33_B s33_L (by decide+kernel)
theorem s35_s_3:SliceProp true s35_R s35_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s35_B s32_B s32_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x3333333333333333,4,[2,0,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s35_s_0
 · exact s35_s_1
 · exact s35_s_2
 · exact s35_s_3
def s35_C:=uC [0x60080080004]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[4,5,6,7,9,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,8,10,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def s35_QM:List Nat:=[1,2,4,8,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s35_C16:=toC16 s35_t.cuts
set_option maxHeartbeats 0 in
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 4 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s35_PM s35_QM s35_C16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s35s:=Packed.states g_in5 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [0x549e4d]
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl (by decide+kernel)
def s35_x_3:=toC256 s35_d_3
def s35_d_4:=s35s 2 [0x2a47cf3d]
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nx:=s35_x_3) (s35h 2 4 [13]) s35_cfg s35_l_3 rfl (by decide+kernel)
def s35_x_4:=toC256 s35_d_4
def s35_d_5:=s35s 1 [0xff]
theorem s35_l_5:LevelN true s35_T 5 s35_d_5:=levelStep_fast (nx:=s35_x_4) (s35h 1 4 [0]) s35_cfg s35_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L:LowN true s35_R s35_T 6:=lowSearch s35_B s35_l_5 (by decide+kernel)

def s36_T:Nat:=0xacccacccacccaccc
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s36_B s1_B s1_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def s36_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x4000]
def s36_C16:=toC16 s36_t.cuts
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s36_PM s36_QM s36_C16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [0x7f]
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nx:=[]) (s36h 0 1 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl (by decide+kernel)
theorem s36_L:LowN true s36_R s36_T 4:=lowSearch s36_B s36_l_3 (by decide+kernel)

def s37_T:Nat:=0xaaecaaecaaecaaec
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
def s37_Z:List SliceD:=[]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=fun _ h=>by cases h
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide)) (by decide+kernel)
def s37_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s37_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s37_C16:=toC16 s37_t.cuts
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s37_PM s37_QM s37_C16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s37s:=Packed.states g_in4 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_3:=s37s 1 [0x7f]
theorem s37_l_3:LevelN true s37_T 3 s37_d_3:=levelStep_fast (nx:=[]) (s37h 0 0 [0]) s37_cfg (LevelN_nil true s37_T 2) rfl (by decide+kernel)
theorem s37_L:LowN true s37_R s37_T 4:=lowSearch s37_B s37_l_3 (by decide+kernel)

def s38_T:Nat:=0xaaccecccaacceccc
def s38_R:List Nat:=[0,1,2,3,4]
def s38_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s38_B s32_B s32_L (by decide+kernel)
theorem s38_s_1:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s38_B s36_B s36_L (by decide+kernel)
theorem s38_s_2:SliceProp true s38_R s38_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s38_B s37_B s37_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s38_s_0
 · exact s38_s_1
 · exact s38_s_2
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[2,3,6,7,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,12,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s38_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def s38_C16:=toC16 s38_t.cuts
set_option maxHeartbeats 0 in
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 3 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s38_PM s38_QM s38_C16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in5 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_5:=s38s 1 [0xff]
theorem s38_l_5:LevelN true s38_T 5 s38_d_5:=levelStep_fast (nx:=[]) (s38h 0 3 [0]) s38_cfg (LevelN_nil true s38_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L:LowN true s38_R s38_T 6:=lowSearch s38_B s38_l_5 (by decide+kernel)

def s39_T:Nat:=0x8ff08ff08ff08ff0
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s39_B s5_B s5_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def s39_QM:List Nat:=[1,2,4,8,0x1000,0x2000,0x4000]
def s39_C16:=toC16 s39_t.cuts
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s39_PM s39_QM s39_C16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_4:=s39s 1 [0x7f]
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nx:=[]) (s39h 0 1 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl (by decide+kernel)
theorem s39_L:LowN true s39_R s39_T 5:=lowSearch s39_B s39_l_4 (by decide+kernel)

def s40_T:Nat:=0x2eee2eee2eee2eee
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s40_B s6_B s6_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s40_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 63 64 0x41041041041041 0xfffffffffffffff s40_PM s40_QM s40_C16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_3:=s40s 1 [0x7f]
theorem s40_l_3:LevelN true s40_T 3 s40_d_3:=levelStep_fast (nx:=[]) (s40h 0 1 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl (by decide+kernel)
theorem s40_L:LowN true s40_R s40_T 4:=lowSearch s40_B s40_l_3 (by decide+kernel)

def stop_T:Nat:=0x1ac333cbbbc333c
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,22,23),(1,0,2),(2,0,4),(3,0,8),(4,7,23),(5,20,52)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xaa00000000,3,[1,2],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0x505000000000000,3,[1,3],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x550000,3,[1,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[5,3,1,4,0],true):=mkSlice (w:=4) stop_B s35_B s35_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,4,1,2],false):=mkSlice (w:=32) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0x3333000000000000,5,[0,2,3],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0000000f000000,3,[5,1,0],true):=mkSlice (w:=24) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0x5050000,3,[1,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[5,1,2,4,0],true):=mkSlice (w:=8) stop_B s38_B s38_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[5,1,4],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xff0000,4,[0,1,2],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0x3333333300000000,6,[2,0,3,4],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[5,1,4,0],true):=mkSlice (w:=12) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xaa,3,[1,2],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[1,0,3,5],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a00000000,3,[1,3],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xf000f000f000f0,4,[1,5,4,0],true):=mkSlice (w:=4) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0x5555,4,[2,3,1],false):=mkSlice (w:=0) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0x55005500550055,5,[4,5,1,2],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xf0f0f0f,5,[0,4,1,3],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x5500000000,3,[1,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xf0f0000,4,[0,1,3],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xa0a,3,[1,3],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xf000f000f000f00,4,[5,1,0,4],true):=mkSlice (w:=8) stop_B s36_B s36_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x50500000000,3,[1,3],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xf000f000000000,3,[1,4,0],true):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x5555555500000000,6,[3,4,1,2],false):=mkSlice (w:=32) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[3,1,4],true):=mkSlice (w:=37) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xa000a000a000a00,3,[5,1,4],true):=mkSlice (w:=9) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[3,5,1,4],true):=mkSlice (w:=5) stop_B s34_B s34_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xa0a0a0a,4,[4,1,3],false):=mkSlice (w:=1) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x5555000055550000,6,[3,5,1,2],false):=mkSlice (w:=16) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,7,[2,4,1,3],false):=mkSlice (w:=33) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0x1111111111111111,4,[3,2,4,5],false):=mkSlice (w:=0) stop_B s40_B s40_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,3,5],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0x1111000011110000,3,[3,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0xff00ff,5,[0,4,1,2],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0x55000000550000,4,[1,5,2],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0x2222222222222222,4,[2,3,4,5],false):=mkSlice (w:=1) stop_B s40_B s40_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[3,1,4,0],true):=mkSlice (w:=36) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,4,1,5,3],false):=mkSlice (w:=1) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0x3333000033330000,6,[2,0,3,5],false):=mkSlice (w:=16) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,4,5,1,2],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0x1111111100000000,3,[3,2,4],false):=mkSlice (w:=32) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (85,3,[1,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_46:SliceProp true stop_R stop_T (0xaa00aa,4,[4,1,2],false):=mkSlice (w:=1) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_47:SliceProp true stop_R stop_T (0x2222222200000000,3,[2,3,4],false):=mkSlice (w:=33) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_48:SliceProp true stop_R stop_T (0x505,3,[1,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_49:SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,2,4,1,3],false):=mkSlice (w:=32) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_50:SliceProp true stop_R stop_T (0x55005500000000,4,[1,4,2],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_51:SliceProp true stop_R stop_T (0x3333333333333333,7,[2,0,3,4,5],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_52:SliceProp true stop_R stop_T (0x33333333cccccccc,10,[0,4,1,2,3],false):=mkSliceEq (w:=0) (vi:=1) (vj:=5) (ng:=true) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_53:SliceProp true stop_R stop_T (0xffff0000ffff0000,10,[0,1,2,3,5],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_54:SliceProp true stop_R stop_T (0xa0a00000a0a0000,3,[1,3,5],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_55:SliceProp true stop_R stop_T (0x3333cccc3333cccc,9,[0,5,2,3,1],false):=mkSliceEq (w:=0) (vi:=1) (vj:=4) (ng:=true) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_56:SliceProp true stop_R stop_T (0xffff000000000000,7,[0,1,2,3],false):=mkSlice (w:=48) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_57:SliceProp true stop_R stop_T (0xff000000000000,3,[0,1,2],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xaa00000000,3,[1,2],false),(0x505000000000000,3,[1,3],false),(0x550000,3,[1,2],false),(0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false),(0xf0f0f0f0f0f0f0f0,6,[5,3,1,4,0],true),(0xff00ff00000000,6,[0,4,1,2],false),(0x3333000000000000,5,[0,2,3],false),(0xf0000000f000000,3,[5,1,0],true),(0x5050000,3,[1,3],false),(0xff00ff00ff00ff00,6,[5,1,2,4,0],true),(0xa000a000a000a000,3,[5,1,4],true),(0xff0000,4,[0,1,2],false),(0x3333333300000000,6,[2,0,3,4],false),(0xf000f000f000f000,4,[5,1,4,0],true),(0xaa,3,[1,2],false),(0xf0f00000f0f0000,6,[1,0,3,5],false),(0xa0a00000000,3,[1,3],false),(0xf000f000f000f0,4,[1,5,4,0],true),(0x5555,4,[2,3,1],false),(0x55005500550055,5,[4,5,1,2],false),(0xf0f0f0f,5,[0,4,1,3],false),(0x5500000000,3,[1,2],false),(0xf0f0000,4,[0,1,3],false),(0xa0a,3,[1,3],false),(0xf000f000f000f00,4,[5,1,0,4],true),(0x50500000000,3,[1,3],false),(0xf000f000000000,3,[1,4,0],true),(0x5555555500000000,6,[3,4,1,2],false),(0xa0a0a0a000000000,3,[3,1,4],true),(0xa000a000a000a00,3,[5,1,4],true),(0xa0a0a0a0a0a0a0a0,4,[3,5,1,4],true),(0xa0a0a0a,4,[4,1,3],false),(0x5555000055550000,6,[3,5,1,2],false),(0xaaaaaaaa00000000,7,[2,4,1,3],false),(0x1111111111111111,4,[3,2,4,5],false),(0x2222000022220000,3,[2,3,5],false),(0x1111000011110000,3,[3,2,5],false),(0xff00ff,5,[0,4,1,2],false),(0x55000000550000,4,[1,5,2],false),(0x2222222222222222,4,[2,3,4,5],false),(0xf0f0f0f000000000,4,[3,1,4,0],true),(0xaaaaaaaaaaaaaaaa,8,[2,4,1,5,3],false),(0x3333000033330000,6,[2,0,3,5],false),(0xff00ff00ff00ff,7,[0,4,5,1,2],false),(0x1111111100000000,3,[3,2,4],false),(85,3,[1,2],false),(0xaa00aa,4,[4,1,2],false),(0x2222222200000000,3,[2,3,4],false),(0x505,3,[1,3],false),(0xffffffff00000000,9,[0,2,4,1,3],false),(0x55005500000000,4,[1,4,2],false),(0x3333333333333333,7,[2,0,3,4,5],false),(0x33333333cccccccc,10,[0,4,1,2,3],false),(0xffff0000ffff0000,10,[0,1,2,3,5],false),(0xa0a00000a0a0000,3,[1,3,5],false),(0x3333cccc3333cccc,9,[0,5,2,3,1],false),(0xffff000000000000,7,[0,1,2,3],false),(0xff000000000000,3,[0,1,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
def stop_C:=uC [0x1032420c862c8290293110720c20643c1808012a1121814424144a44089502f0540b81682c20f2563124844188308092a1012424124a41408010304e0981282418124220243040c818230440844148302003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e018028040060080080044,0x43022a300cd48586151880a102a3111420145212c3128d462485c6099a90a1418c4b3519210144201820a8180586251a807082a062062620283128d42588351890a0c4a3518820a40a30c8c440c9510693110321840a30a8c48546151888a102a3110221832c40a8c4400878c293118a24222c41a8d040c9990612b1f,0x31718908066a62e312104cd48546191884b8c4a3519610546a42850e312cd464440d1090a1400c4b3521819510566a30c4c42546251a8c48c023519520946830a40c8c41b0c010620420c20850a500312cd4440605108c010428428318966a31220a8d4c2c8546259a1439400c4b3506232a20a8d4400861439418c4b351c,0xc490623521a11518066a31241e8d4a10a006259a90a1420c4b3509520d46262e20a300cd46548191884a8c5a3530521418966a60032a20acd445461d1a90b1400c4b3518218946a60e31220acd462c6251a8c590b8c133511518046a22c30a8d4850a186259a8c48828c033518910518266a3122028d425c8351888392119,0x62441485c60a1a90a0c4880b3518931710518086a22851e40acc48606244159a88a8c223521628718966a60632a20acd405c6251a98b8c4883b3530018910566a42e3128d461c65441d9a84a0c4a3519410546a12841a8c46506244159a9800c4883b3520b18946a43031220ecd4c0c6244159a8cb0c4882b3516,0x14c8c308033521a18910566a42830a8d4a0ca006259a98b8c288033521618946a22a41c8d041885c6099a98b8c48c433501718546a232500312cd46249a84a90623520b26820e3128d462c9a0c38c2a3501518946a20a42e304cd465861c4159a8c112119710546a23230e20ecd4858a0c6259a94c8830c033519,0xcb881a3501710546a60e32a20acd485c6151a8410c4a3510618946a13232e206cd4850a146259a90c0ca883b3518918546a33220a104cd44642546019a94d8c5082b3528528318966a3124d0a3ca008159898b8c28c233510510146a02a20a8d48504151a88c8ca040b3521718246a42e20a8d465440d1a90d0c4883b3519,0x6184546019a8c1082a3501410546a30a2028d460c6251a98b8c4841b3511718746a41831220acd4c5c6146019a9018c4a3518010546a4124d086ca086259a8400c4a3518908146a22830a8d46186251a8c2882a3531718918466a30e20a8d4c0c62441d9a8418c4a3509518046a30a22a300cd461c6251a88a8c2a351a,0x45c6151a882840a3518310546a20230c8d46642544019a8ca8ca082b3509510046a23212a306cd462c9a8810c2a3510718746a132316312cd486065440d9a8c513501418546a43050a312cd462c4151a9000c4a3518918446a31430a8d44049a9cd8ca8ca082c3511918710566a41e31220acd46284151a98b8828c1b351a,0xc48c423508226a3004d44044191a8c293518210646a30e4d46089a84a8c423509918a18566a20a4d4c588304159a88a84023511520c46a02c20a8d44089a841082a3518b10646a0d0c2ca148319a8ca883a3521828118966a50c500312cd462c6151a9818c48c033520718946a60e31230acd46544011a8830c02351d,0x4006151a84193518508146a22a1048d46544111a98a0c4882b3501618546a2063128d48309a8ca84123530718910166a506504312cd4c1c6246019a8cc84a881b3519510646a10430a8d44546191a8810c323518918146a30e3148d4c506242059a8c488123518110546a60a410312cd42546291a8cb8cb082b351a,0x18426a40630a8d480c4151a9458c48c2b3510610246a4064d441c9a90793530018910366a30630a8d460c4191a8c308023521a19510566a30a4188d4c188506259a8c49428c433520b26a41e20a8d48304151a8c00c2a3521418510166a3124108d460c9a8838c2a3509921718966a32e4128d04144091a88a8c1a351c,0x4b080a3520010546a30220c8d46548211a84a106a3418218546a43050220acd426462c4159a90013508126a60e22a30ecd406c85c6259a88292918126a12a4108d46106291a84a8c123518218b46a41620a8d462425440d9a84013518626a312328102cd46209a9429420c4b3510026a12a3068d44189a90b1428c4b351d,0x8504144059a8818c2a3518518846a40030a8d48504051a84c9400c4b3520726a61630a20ecd48209a8cc9418c4b3518928710166a3124e08586251b90a1439400c4c3511919708266a30630c8d46286191a8c28c0a3518018646a32a1008d482c6151a80a8c2a3521418946833450a410cd425c62d1a9061829040c4c351a,0x9510346a50e50c312cd46582051a8c2907a3510426a53631630acd4c0ca146259a9061428c4b3511919720366a53631030acd445c6011a88a8c123539b28528418986a30a4108d462ca1c6259a9801428c4b3510318646a2064d44144546019a80c90b8c4b3521418610166a418410312cd485c6251a18288a8c033518,0xd462465c40d9a90610423510611518066a60031220ccd4830a148219a9858c2882b3511a09518066a22a41a8d02544091a8ca0c2882b3511608146a31222a30ccd4c106244159a84c9418c4b3530611518066a31232a20ccd426482c6259a8cb0c2882b3518911508266a30230c8d46246582059a9061438c4b3517,0x10511518366a32e1048d426465c4019a9059438c4b3520d268502500312cd483482d1a18a906082b3529918a18466a60e31220ccd446465c2019a8c58c323518911508066a606312304cd485c6291a8c40c323511919708366a42820c202cd445c6111a9079438c4b3509618146a23450e312cd46006051a80a106a3418,0x30a42e304cd445420d1a8cb841a3510524240e4008d4c1465c82d9a8c48cb841b3519510246a60a328202cd4c248304159a9828cb88133519618b10566a50e1325003130d4e6ca14a006261a8cb88023519408146a43051230acd4c1c6246099a94c8c30c033519520b46a60a410400cd462465c4199a90d0ca883b3517,0x25482d1a8cc88a84033530328918566a4285085003130d461465c40d9a8cb0ca882b3530b19510566a03050e312cd4c1465440d9a8cb080a3530028918566a51251030acd46684142099a88a907a3509520f46a60e31230ccd44142546099a94c8830c1b3528b18a18566a31422a308cd46248391a08d04a8c1b3516,0x9918b18a66a32e4108d465c4191a90390623530018910166a60e31220ecd4c1c6242099a8c30ca881b3521b28218566a30a32a206cd483c8311a8ca841a3511520f46860031230acd4a1ca046259a8c10c323530418918066a42e3168d426ca006259a9068c5a3421718846a428314202cd406ca186259a945940106b3418,0x13232e410cd482c6291a8ca080a3528328210566a32e1008d46244142099a940940082b3520d18946833222a104cd4a648206159a90a0c5a3528128018566a42850c202cd446825483d9a8c288b8c033518018b46a30a32a20ecd44586051a90c0c48c2b3528628318966a3043068d465c41d1a90c0c488333517,0x61845c6019a8c58ca88333531718118066a31422a30ccd466445420d9a80c9430c4b3520f18b46a73650250020b0d48606246199a80c9438c4b3509b19710366a33412a204cd461865c40d9a84c90a0c5b3519418508166a12851641acd0c5c61440d9a8cb905a3519710446a4064188d465c4091a90a1838c4880c3516,0xa6c8206159a84a901a3538718921718286a60c32a206cd48586251a0cd04a905b3509821518966850e2325003130d4c1c62440d9a8c28c223528328218566a42e1048d44046291a9818c488333519620946830c42e304cd486062420d9a9439410c4b3521710746a51650641acd0a6461840d9a8c28cb84133516,0x8288a84133519a09510066a23250e302cd485c6011a8ca901a3530430318910586a23412a304cd4a2ca286159a98b8c48c3b3539b28928818586a13231430ccd461465c41d9a84a880a3530318918566a61630a104cd46586142059a9838ca883b3519928710166a42e30e8d426465c80d9a9820c4880b3515,0x33420a202cd4e6ca04a006161a8c59420c4b3518718646a3163148d460c4011a88c8c0081b3521710046a22a4068d485061d1a8cd08b040b3521710246a33412a206cd462465420d9a98b8c28c1b3530018918666a4183168d462445420d9a80d9438c4b3521830418910586a33220a102cd440c6011a90b1439400c4c3517,0x6642546299a9839408c4b3521419510566a51250630acd4a6461c4159a88b082840b3519710146a22a4048d0c1062440d9a90d8cb040b3520020846a32c50220acd465c80d1a90b9438c4b3518019510366a7365025003130d4c1c6246219a9820c48c433531710518266a33220c202cd4068a1c6259a9458c38c2b3516,0xca940082b3519910518366a41050e312cd466441480d9a8ca941882b3519910520066a33420a102cd4a24a006159a90a1448c2b3531718510266a02c41a8d026ca0c6259a94d907882b3521518946e60a312300cd4260a4c6259b8cb8c5082b3511928018566a132504312cd46644146019a9858c2840b3515,0x8b0c2840b3509919610566a30a22a306cd4a6c6504159a88c8c38c2b3518909518066a42a3128d06506284159a90a0cb082b3519520046820a12a300cd46144542099a9cc9439430c4c3521418910566a73242850c3130d46146542099a9820c48c133538330521418986a30a50e202cd4c1c6242059a9ca90c0c48c343515,0x30928520c66a60a418312cd4850a10a0c6261a9800c4841b3531f19418910586a60e312406cd462425460d9a9838c490033519a10520066a13231620ccd486ca1c6259a8cc94290433531d28628018986a53020a302cd446c61c4159a9839800ca882c3528b28018566a61242830acd46648504159a90c1438c4b3514,0xcd90a082b3530b18520366a61241830acd4a6c82c6159a80d8cb082b3501919610566a4286083122030d4658a0c4159a8cc941882b3530318918666a33250420acd4668a044159a90d8cb082b3530718918366a31250620acd4464a0c6159a9800c4840b3519628210566a62e30a104cd4c7c858a146261a9828c4881b3515,0xcc8830c1b3530718910266a60e312302cd461425440d9a8cc88308133519a10510266a62830a102cd4a2ca0c6159a8ca8c5082b3518509510066a606312100cd4a6c61c4159a9858c290033528710518166a60032a20ccd46142544099a8cb140082b3531418510566a60632a20ccd466485c4159a84b880a3515,0x10519508266a33050220acd466841480d9a9848ca082b3510509518366a60e62e31220f0d44646186019a8c4882840b3518918710766a41841050e3130d46644186019a9818c484133519a10518066a73650a50841b0c4e1c62465c40e1a90a1458c2b3531418510166a20a32e104cd4a1ca18835989c20c48cb881c3514,0xcd940082b3530021518966841832c20acd4664a004159a8cb105882b3518918518066a03e42e50e3130d4c1cc0062440e1a8ca082840b3518918510566a70831242e3050d485c6584159a84b100a2918611518366a33650620acd48306246159a9061458c2b3519520b46833650420acd466841460d9a9858c28c1b3515,0x3a42e50e3130d4c1cc0c6544161a90a1439418c4c3518918618066a73650a5063130d44089a0cb0c5082b3530330019510586a33442820a2030d4860a1ca046261a90e00c9438c4c3521819628110586a50e1325063130d44548311a0c48c3882b3530b18518066a23230c306cd466c85c4159a8cb082840b3513,0x50a312202cd46244146059aa0f9829820c48c053519720046870a42850e3130d4624a004159a9859068c4b3428528420d66253e60031220b0d4c5cc1c6246221a98b9820c48c443528928020d66833c20a22a3010d4c206144159a8c488290033518a18510566a23a03050e3130d461c6144159a88e98b8c28c243513,0x73031250a3110d4c1cc0c6246021a9438cc9418c4c3539730518918086a4004d062861c4159a8c4882901b3518931710518286a70e31212a2070d4e14820a1c6261a8ca0c3882b3530730618918086a73232e32c20b0d44049a0c48828c1b3538711919408186a42833220c2030d462466ca0c4161a94e8cd0828c043513,0x30530418918086a60020a102cd46244151c04f18b8c48c443509c31718918886a22a3068d085462d1a08c907104b3430031718908386a12851241acd0a1c86ca086261a88f18b8c28c243520b18946870831212a2070d4658c1c6244161a944941906b3420f26833a20c22a3010d441c819829818c48c043514,0x19420946850e1365003130d4c7465861c4161a8828c08c033510518318266a61641a412cd0a0c264a086261a9c38c48c30c043520c385208287189a6a03c62e3121010d485c20d1a84e9419400c4c3518930310518086a4044d0e1c6242546021a83921620d18966861660e32a20b0d4c006142059a9c20c48828c143514,0xe5486062420e1a9818c284133520c28318966a60620a300cd486061c65441e1a8ce9818c4882c3530010518366a70e5025003130d4e6c624a146221a9ca9838c48c343528309928018986a70e31250a3110d4e10624a146221a90a0cb0c4882c3530b18918518086a20a62e3023010d4c7c830a146261a90b1439418c4c3512,0x70e31212a3070d4e5c6644146021aa0f80c80c1438c4d3519430718910586a41c4d0c0c4142099a9061838c4882c3510618118066a70a41850e3130d441860c6099a88e9800ca88343518026870e3123281030d4e1c62441460a1a9061458c48c2c3518226820c62e3023010d44548011a0cb0c4941882c3513,0x70631220a3010d48606242059a90613439620c18910586a43060631220b0d4e5c46461c41e1a8cb0cd940082c3519619b28310586a70e31232c1030d44586051a1048c5a340941814684162048d0c2c6506142061a8cc8ca082840c3518919928310586a51613231430b0d4e6c624a1c4061a8ca8ca0c5082c3513,0x6246504142061a9818c48c2335404189317105180a6a60631240ecd4a7c83c6244161a90c142880b3538718910518086a70a4285083130d447406c6584161a94e9830c48c043530318918766a622526312cdc6244646186021a8cf90a0cb082c3501218947070831220a3010d485c60d1a18f90a0c4880c3512,0x101c62441485c60a9a8cb14d8c5082c3518920f46860041a312cd101062441485c60a9a8ca94d8c5082c3529c09920b18986a50e1365063130d485460d1a0cf08288a84143538718911508286a41e60e31220b0d4678c148206261aa038c498b8828c053509820d18966860642a312cd0c186246019a8c48cb082840c3512,0x10b1078c4b34209101468430312206cd4a3ca388259a1cd90a90a0c4c3421521418966851e41a412cd0a3c8388259a0c48c0081b3530320d18966841a4128d08248391a03831720d18b66803603450e3130d4e0062425440e1a80c80c1438c4c3511518046842a2028dc860c0c62441e1a8cb0ca0c4882c3515,0x21621518966860660031220b0d446483c6259a146946104b3418921708366a60c428202cd482483d1a18290a080b3519e28518910186a42e42c312cd0a646184059aa018c498b8828c053528518a10166a410506312cd4e0c62441460a1a8cd142880b3530f2151896684184105063130d48508346259a1cc90a0c3080c3514,0x43460631220f0d4e0cc24a148321a90e0c484a881c3520c28728318986a41050e5063130d4830820a1ca0c6269a88a901a3438718918010386a3124dce64850a184061a84b104a2906e30e41485026ca0c6261a90093421409928318986a3024d0850a144059a90693739b28d28c2098684064d060c9a1428c2880b3517,0x60060831220b0d4a1ca2c805949839818c4883c3538520c28318986a43060e3122070d4e442608586261b9c18c48c3883c3507]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[2,3,4,5,8,9,12,13,18,19,20,21,23,24,25,27,28,29,31,34,35,36,37,40,41,44,45,50,51,53,55,56],[0,1,6,7,10,11,14,15,16,17,22,26,30,32,33,38,39,42,43,46,47,48,49,52,54,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[4,8,16,32,0x100,0x200,0x1000,0x2000,0x40000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x80000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000]
def stop_QM:List Nat:=[1,2,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x400000,0x4000000,0x40000000,0x100000000,0x200000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x40000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (80,10)) else (bif bt v 9 then (78,10) else (75,10))) else (bif bt v 8 then (bif bt v 9 then (74,10) else (72,10)) else (bif bt v 9 then (66,10) else (62,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (53,10) else (49,10)) else (69,9)) else (bif bt v 8 then (68,9) else (65,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (64,9) else (60,9)) else (bif bt v 8 then (58,9) else (56,9))) else (bif bt v 7 then (bif bt v 8 then (55,9) else (54,9)) else (bif bt v 8 then (52,9) else (50,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (47,9) else (46,9)) else (bif bt v 8 then (41,9) else (32,9))) else (bif bt v 7 then (70,8) else (59,8))) else (bif bt v 6 then (bif bt v 7 then (57,8) else (51,8)) else (bif bt v 7 then (48,8) else (45,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (44,8) else (40,8)) else (bif bt v 7 then (39,8) else (36,8))) else (bif bt v 6 then (bif bt v 7 then (34,8) else (25,8)) else (bif bt v 7 then (22,8) else (2,8)))) else (bif bt v 5 then (bif bt v 6 then (43,7) else (38,7)) else (bif bt v 6 then (37,7) else (35,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (33,7) else (31,7)) else (bif bt v 6 then (29,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (27,7) else (26,7)) else (bif bt v 6 then (23,7) else (21,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (19,7) else (18,7)) else (bif bt v 6 then (16,7) else (15,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (6,7)) else (bif bt v 6 then (1,7) else (0,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (30,6) else (24,6)) else (bif bt v 5 then (20,6) else (17,6))) else (bif bt v 4 then (bif bt v 5 then (13,6) else (10,6)) else (bif bt v 5 then (8,6) else (7,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65542,5)) else (bif bt v 4 then (65541,5) else (12,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (9,5) else (5,5)) else (bif bt v 4 then (4,5) else (3,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0xa2920a90cec14508f481432a4885c4814f91]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=[]) (stoph 0 1092 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nx:=stop_x_3) hs stop_cfg stop_l_3 rfl h
def stopd4_0:=stops 32 [0x5cd9f19e0715419b3221c3f87c0d199a5e070d426529944732e2228a30d1f045e05ccf8645dcaca2171f87c044fc12f9f03200995a0e0b81f2e230d2e0a336d221737110f96a22ea11ec151450068f93e2c0823da00f040a7d082a09c0c205682e67220468fa22185c4814f8a200aa4e5cf87]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 10 1092 [0x12944a241121893ff2]) (by decide+kernel)
def stopd4_1:=stops 23 [0xf8cc93289d145f1f0f8651435a0e847fc50aacc28a685ccf81908ff89911588b99f41228a00d1f8047fc4c88904d0b9a7088a2847a07466cabdc1255a2e268fc112af7092adf011e7c91444cac0a29a087c3e0cda48bc1559f0f8a267f068f99]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 4 1092 [0x3ff112011182]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 32 [0x66e0de1160083230fa46146c9494ef813518c0d3087cc77846519d844add45cad613079f2ab0895ba1f2b560f4ba3ca2329cc2d505d3684288ca19c839886b030727289549cba07e1b5a2c399ab0e5d25c015487787ba701ccd54bb460d087ca666a1ee87cace026d4f94f4b655d209e862f94ba413d0c736dd]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 8 1092 [0x66cc2259d044590b]) (by decide+kernel)
def stopd5_1:=stops 32 [0x30479029f0550088d1fc221823fe1f4510088d1f9220823d6000de081538a20823d8205197008be1f82630cedaa282a6930c116e91443cee0ce432c4c68dca218355e3f22ef451027488c205682e6d061715a8a20468f9263081541713531756930c5f6b514472a0861a13b4e51c4eb6f7337c4e7]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 26 1093 [0x62d1cac42231ca47aa65f611ffff6a88508fb3431289144b3ec5]) (by decide+kernel)
def stopd5_2:=stops 32 [0xe13892a7eb1e75bba4be63a4844c494fc33b897ce7cf8592422624a7d19dde16c92fa1f2473e93622624a10f81d0f90c2f27e09804440e7e01162f2c832239d3f0a8d1a6a84786ab44fb0cd05e5c2a382f03e401a3f48a208f60a87c80347e514411ec55342f2c832269508f13b62a8ba80347d15e03aa0823d6004468815395,0x1220d843]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 34 1098 [0x1eed3ff1158f7e13eed7bb5f954bf9508a81c651154114c1150114c944520451045025113c113ca622702271eed6653894652]) (by decide+kernel)
def stopd5_3:=stops 32 [0x83ac1776b22ea318ea0ea2ea224370a86399728a2715e02c6d51f8e7818b32898ef034c06f02e67c5944c7781a5030b8fc3e038e6996444c49543a89c5784a18693945130ba023c4742698eb0a844f2c266909fe806875fcccdd678735b61c521be0219d10c3451395]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 18 1111 [0x38844beba3890bf557d54112490891248c72fffe7a]) (by decide+kernel)
def stopd5_4:=stops 32 [0x11209da5d0c2e6cb288d30efc506f038a7cb24ce690f989f84b6887150fa80a089847a1d4483e87db1a33353cea2413b4ba1866d36470cc74922347e190c387f0f8592488d1f4643781c33e593466681c343e4be30d95cb1d26931b1c1703e4638ca0aa261d0f91868fd9]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 35 1097 [0x23182fb542310230823102309ecdfdaa945f6abefa11781180117c1180f6a845f045d3efa117c117c117811741174468fdaa17daa11702d89]) (by decide+kernel)
def stopd5_5:=stops 32 [0x4d2c41f63640e63a382e07c8471961944c3a1f2c1776b22eac3a486d22715e02c6d51f8e7808b32898ef034c06f83367c5944c7781a603782ab3e038e692b2e020788d2a711904f43129a5d78899d26745d4410ee32627f18b28821dc64c4fc1a3e594438a9d]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 25 1121 [0xbf9d08d21b88d008ce0a233023386e2338233023302fe74232823202328423201117f2a118c2]) (by decide+kernel)
def stopd5_6:=stops 32 [0x804468fd0908ff89831588b99f2490088d1fa2211ff13062411733f288a280347c1131de011ff0f85919b705c5632011783f82430cd9579f849008bc1fa2218ab45c4d27145130c957b64862ad6a8a208f699002eecb2898ef008f4aca2f0e3228aa36562b16011120fc4e098cd957a65862ad1713e532e92534754457210f9d,0xaadc17338c]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 64 1113 [0x8ce08ea08cc08e808e408de0c4e2239823902398239023802378238823802378234059111b8d888ce08dc0bf5508da08ce08cc08d81442223682358236823602351f111b028911ac11a89446102223598c46a199b8c7eaa97a228444670a223304ccd25fffb]) (by decide+kernel)
def stopd5_7:=stops 32 [0x1349a42243bc058c5dcf8abf1996c28a6947787c53ce0ec8bb95d7cca263bc3c359145f8836c42c61f3492208f1c13e01f2685e4f80026549133a1f2ae8ba847a18750c36c4b331d0088d1f45431ccb2aa262bc058c23cf8551450068fc3e004411ff1399]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 46 1119 [0x3311e8944782511e411e066cc4780516e22fe15f8500b00a02c1288d21c6a241d644477083a2092299451523f854b8c476047504740471047604732511c0119c2]) (by decide+kernel)
def stopd5_8:=stops 6 [0x134903a01f268704f874899d0f92654ba2ea2ee9d]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 4 1145 [0x672933]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++(stopd5_7++stopd5_8))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 (LA stopl5_7 stopl5_8))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 32 [0x61ce222096a270c3a37821c14e7c758811b58539c46f20cf43082c43e5d39b4fa419e8630d7441429d3ebc00419ebc0018424faeb800be51c0073688815f61fd3d87d5761ed21e57d7f5625487748754fa0188c424f80e151087cea15e14efd]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 27 1092 [0x289c4a2710ecc22516631389b97c8dc83bb9793b967cf1c3c7]) (by decide+kernel)
def stopd6_1:=stops 32 [0x413f0ca068be41978659e14a3821f1b4aec12a70079699e20c22093c2b53e904fc30c3a2f9067a18ee840c4087cf23861d1f426e2043e7900c568081409b4fa419e8614d758a429d3eb13ac4441fd42c40a30a7477881161f39856afa1ca9fee57d62ee15630efd]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 11 1092 [0x4baa2b3d62ecf3870f6]) (by decide+kernel)
def stopd6_2:=stops 32 [0x119ac04c507138ca082bc25cf8ea02c1c3e33a7cb3d2d950d74be4be9067a1835d41f174833d0d216e857906b856a7d78002bc384f97623484445a162125054df112a103a62128fa112c20cdc32d70c31c10f9d621c81442a3b8619c52d166670d750a000c71093e7562b08fd]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 25 1094 [0x661118b32f91b933088c7bf21642f3b3cff6d77e6e2f3e7]) (by decide+kernel)
def stopd6_3:=stops 32 [0x8932691228babaa403e05903021d1599f6d88f1bd0853f2310897d0853d2311c80569dd0e108a20a0e87c26c41c21143941d029b08d74e8d3f119508f6419e860af147cba3fa5dc228587ce61021569f44b51bc8399860430fca60086d41f1d483370cd5c21f30415e38ff5]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 14 1098 [0x16ffcbd37ed9fbf7d3bc776d6]) (by decide+kernel)
def stopd6_4:=stops 32 [0x4508e3e756866a8000ef0f73e1f62f462d4be1de11913ed10e908cc203bc3dcf87c37d2f68a7c4ea44da6f0df55e21a34f2db809bcd9422777822005f9f1afb29a1c644c90107787b9f0fc4ba44aa6fa813adb4a7e02378460c26b56d0078bf4f8ca1df503dcf9d]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 19 1099 [0x23f05724941346ee122c59b8bf7e8e2af7e900a85a8d37daa]) (by decide+kernel)
def stopd6_5:=stops 32 [0xc621dec7472ec2a90ef628491f0ef0f7547c0cd58bb06a9a454b2b8fa9d2b0d229d91c3bd8b8fa87bb0c5ed5de8aa43ddd1d8b56bbb344277471f550ad87ba35c0077b8b8faaab9d2b884a11d1e29595c3bdc5ce95c42518d8e0228da1f15c37d9bb41810fd7]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 55 1100 [0x38fc54113e9374890bc7f0d1bfc3491f9a8622fc249236b1a4312178f5f751658c5ea2f1b0480166b617df94175518e51fe0a542b536d6]) (by decide+kernel)
def stopd6_6:=stops 32 [0x7947b84087573016078cf9d490f2a3b855aba906b30019b4c604639906b50019d547959d42340060e3f389067618232d906761862ad845581838fbcb4c663bc4a542c2d4f8db4822b980b016a7dd62bc37844cce603b583e678ad48ab4327808de4b2818650020cfed]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 11 1098 [0x8a808a608a808a608a808a65ac9f372]) (by decide+kernel)
def stopd6_7:=stops 32 [0x61149e3e1b48353800cd8e1021d8ce41a9c00674724a189ce11a003071f994832f0c1193c832f0c3193c23060e4ed0850898f842f20085a8ce856f10a4f97c588de85685287e005ed49c62e3043927908364f8ca419d866b63869d8f241acc0066d3b03ca10ff3]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 17 1109 [0xe845d749dfff35d1459754df5d55]) (by decide+kernel)
def stopd6_8:=stops 32 [0x6370ffb0bfa1dc3a5c9c3042391c3a5c9c30461e3e638012f0d93e6784b76351fc5a88b31dc0069a338f18457518f9b2119477243ca30f87320e6a1823954839a8618399272ac0431472020841746f0b56500f9b50c486e602348623bc41c285a9f3692c9c46f2293c10fed]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 14 1110 [0x1ff9b2ab57d65044a2451388448d]) (by decide+kernel)
def stopd6_9:=stops 32 [0xc722ce112e106a70019b1c2043b19c225c20d4e0033a39250c4e708d001838fcca419b8608cae419b8618aae397ade4090460c3a7480097a03e670c18b940cf58b95a95bb2b99eb152b534d558de126f16e3b99ea3e56a56e97ccf51d2b534dd]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 26 1112 [0x12cd75d08bae97ffba6ba6ba6da9e4ce52d499e32]) (by decide+kernel)
def stopd6_10:=stops 32 [0x866cce7846421f1ac00c4333e677831eb11946f20e5a18239348396861828fc9a1469ce1178c10c147ce13c436aca112c20c9c33477f1846cefe318d9c52800e0d33e65c4c768d31e9625dc3b434d6763b0efc9408b0070307253a7]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 33 1117 [0x3ea95346269a1137b6aaa6e534d57dc935ff847aa4d2849355fd96d374cd9b]) (by decide+kernel)
def stopd6_11:=stops 32 [0xc28e051a400b393d263700e9c9e51449b867cd0e09905494a4efd1847277e8c63938a7073929658002747e4eeb13370ed04c7263238e0238c8e3818e02617fb008825600f8cfcf84f88dcdf020b93ea700c7ee7]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 40 1118 [0xeebfa515b7ffacb57d658475c69d4625a84422ee64ea4ecb57555775366cbf537f8d7615aab]) (by decide+kernel)
def stopd6_12:=stops 32 [0x18232d906761862ad84504a8c1c7cf2a1a5dc2545755cc28c2363e338004c8a7c27946ce302363f3180643047c4f17a91768443891dd06583a9710d5a08132d0ea5a0086ae4e114be50c6805062708c18c18f459808a74b19011788949003e08513a7]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 37 1120 [0xb59d28eb2ce2915458446245f3f945dd5d29fff4a288c7da8c5d77518bffd5dcb52f]) (by decide+kernel)
def stopd6_13:=stops 32 [0x8c348c15dc39537dcab855a7538c9c3d6ccea1e098dce2862e73672e1431b4317c480517e83895dc826e19571d893a8f58d4a062c7a51bd21d5a41144061159f17806474ce405fa1b8d7804808625389ee0fea3b9067619ad8e1696792012a10fbb]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 10 1123 [0x97a72e6d30891a6bb]) (by decide+kernel)
def stopd6_14:=stops 32 [0x8727197896a37878b408915c07d9c529c024051822f1186e8fda6f591928ee0a00a39f1cc0194cc3e654b7388de0192c11f09c4f5924e1f0f8eea051844771eb1a95062f10f49f358ee9c46612d44e301437dc7ac6a5b3b650fc4cdc7ad3be21a95ceef718b60f5e25ce3d235288c748c5c4f7]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 14 1124 [0x27565d5fee91fa0896ba844632f9]) (by decide+kernel)
def stopd6_15:=stops 32 [0x6ab8fc9a275308b7511e75d37f44302347e5320ccc3136b14c8399861cb729900fd719a271713b7383a98459c1810c349caa41370c55c63e24da8ea005eda4af010c149cc24da4eaa220871f294010d8569f3ab26902eccfa204c759351c011a3e5d15908f7]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 76 1127 [0x14dac406b03c06b3d9df44284462b178dc43ceea689b21406e3dc8780dc1673315a917d201b82cfa568f216c2dbd8a51388797a42e7c3a7fe29bd85b72d53755df5f8a95c5fdea5d32a5]) (by decide+kernel)
def stopd6_16:=stops 32 [0xe0ba44f261f219ca6882edc2e40eeaa2ead2e18bedcaa57ae170c116e95443cee0ce432c5c68dcaa18355e3f2afd5432278a89db9c00320411eb0815aabf1d06f0f514408d1f45c814d5fe2c003783ea99004a07d878b13b278b94107eb68c0240fb089c1386043068d3d3]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 95 1146 [0xf7114368f24a9c450ca9751f61128fff295a7a2b13ec530688e24806f0e2406f0ea4f24806f0f272037847129d25978cb1101bca8e4653492cd330924292772f8eb3e8c406e0e2b1a655244d254d2392292229c904ca4111897c55ca3fe34ed35387ac406b0bd]) (by decide+kernel)
def stopd6_17:=stops 32 [0x4565143e376510d541f44c7782663289a4bb196111ec6a542723d2d9dd08ab371a935ac43d27cce22624a875b6e4fd49f7ce889a8909db04be6ba73ed6ef0eb222624aa3e73ea25e156cd058226c7cc0cdb822ae889892b074019daeabd0644085e5397]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 53 1168 [0x35ca68501bc96580da4bcb9b50944094409300942093e0a037824f024e02500cd3fa127cf4501b81274126c6624f024e8cc49c049b049a0499049919b3126001d812606ce8501bc94b27cbaf624b854d05a]) (by decide+kernel)
def stopd6_18:=stops 32 [0x936246ce112c20cdc304657249159c52828c7043e3a9066e196b8b08e287ceaa26b11dc83370cd5c70b6abac02826a7c39842bf5802454e836111dc50573e0089d76a53028ed9c454b32f6f7d218d287c2d0ee963e6718d0886f0022a50fc4f6828cb1f19c4569143e37b43baf7]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 5 1187 [0x110f08db2]) (by decide+kernel)
def stopd6_19:=stops 32 [0x28ac040fd96f43d0b56da717010223350362b7904bc329e290716d54c0101b38f689aa3baa60080d9c61451d1dc83370cd5c7040e33e3a8617960b804468fc2a746418dc021db19c334838cd138b845b869b54334b907350c29aaa41cd430c1c513d5]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 21 1188 [0x3aebbbf4bf4fbb41129a8501bc95d14220359e90a03700fff6]) (by decide+kernel)
def stopd6_20:=stops 32 [0x8d948d748d548d380813541852de87a75adb6345233d6f0e54bf729fa102ad36ac60508f6b01eac2426ac2c50c2850b01eac2428ecce68613adb51050c860237ba58a20b8085ee96286754f517443f808653588805aaef]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 4 1189 [0x10c4239]) (by decide+kernel)
def stopd6_21:=stops 32 [0xa78a3b026a6a50051cf8ce22620494f875123e116cae8ba88d247400849c9389c7f49dc0248cb1384e9fe21954f87467500d1747b44d541858028e7ce6b0778c68a3a4207ec4d4f99dd0fea02847ed0f6f8026ab9c7b537c01355ceeef18560f6c05ce28e26a88dd48db80813541851de68701464fed]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 13 1191 [0x5021037142229044a2a4231539]) (by decide+kernel)
def stopd6_22:=stops 32 [0xa6c232e8408aeb3a9067a196e8658467920cf4335d08a0811838f9e638c8c8c9964723e885856b7951b4f61361b610f9e510c6dd06f64582313ba218dba0b04ded379728440db9770b31810f8e7190ed2003de1e27c5f1c28c261907d12063ab5e6917402426f3e27091be8f629f004d4fe7]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 23 1195 [0x7b1dd76cebb6b1464c64eb213212efb14224280da1b]) (by decide+kernel)
def stopd6_23:=stops 32 [0x3a10093a6822853423d2e8bc886f597421f0f84d9d7a5d20bd65b0fa88705d9f0ec74a4738dd0c2f2c1d009391f49703792d955d0d57110e69d0c116a2e8048e022749702bc86ab888734e8608b517402470313c963949ea8db793af1c10f9749442b503946d1f426c8b421f3c8061547d4451c10fbd]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 45 1196 [0x4318bb80de10a5b6d0a0358b1d33f4dd98acd9fa04586edeb3171ca0f0f1406b29eaf43cddbdb3a11d62eccb387]) (by decide+kernel)
def stopd6_24:=stops 32 [0x91c044f12e06790d568322707402470313c2520e721823964839c86181967d590ad1f5142baee214ecf241ce430a087eb25128fa41ce430c147d5920cf431dd0816056b7920cec3065aad8aeb730db6f2419d8608d6c36cbe906761820461f16d97d429a74210f9f]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 15 1197 [0x1d921e1e280d653f41f6b3b676d62]) (by decide+kernel)
def stopd6_25:=stops 32 [0x360187cb64111d03f0c91e0e1e2d27c031e4688e915380ff65380e4d09247031388e3c523bd23b484663ad1ec44d8f981ab7092b2ed008c7344e2fc1d4c22ce0d2861a4e551191cb4f6417acc21f510a0bb3e1d61745851ba185e583a012723e92e06790d568322141139d]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 37 1199 [0x1e1ee74d80d82bf66cdf66ddb04485f603581118fb901b8771bb8445217ffac66c5c7a9c4a]) (by decide+kernel)
def stopd6_26:=stops 32 [0x11eac8f308b4dd0c38ecb68879d833962248651f1a365d0c1aae3e75f5d0c89c75fb3c18276aba486e0b1baafc73c0c75917350617155d44c7f82db34116cbbe1ada7db0f844b84022da044b8403380088d1f8743c55790c030fbb]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 81 1203 [0x144d04d735453ed24d7342d34d7359429a4901bcba924092691562f198d46e3d12a291692489248558cc7224295848a4296406e09a2280dc10a037051cc84966324a327dc7fa56024cf7d1406e2a4aa928501b8016801bcc8a857228d]) (by decide+kernel)
def stopd6_27:=stops 32 [0x9198cf84e898fa28a845cae55754759d9388c63ea3a4fcd1d858acf63ed8fc7cb23dd9ea27b3b44d20a3e676c44b55d1c1703e4638da0aa251f0f90ccb6882ed46d075ad8ba8c63e83a57c6bd85f66ba1aae2271d39170d15d34b0da0c38e3022d3d9]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 47 1203 [0x68a6c06b04c93d132401b8b07dbd0f0fc7e87fae53e898e0a03582898c3a4898a09887b1320144c32c2c94898209805bd949362bb4d4b4fffd2]) (by decide+kernel)
def stopd6_28:=stops 32 [0x1871517d9a5c240123339f13a8e90490340a9a07ea06d908c856a7b1e14fb41f5016655044c00929f0e9d187ea3f9010c8451fe86c18ccd42488af4f87d07cdf0d1fa8baf9d44624684ecf86c386abbf1a0de1b64922347c3e38697fe18906f07c5b00e10ecfa7]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 75 1226 [0x5efb366fb376b3b602108f2160a53a406f0850f140840622e47d947da308b32745f73a2d04522280de2c5e202d03166512cfa037029144bd01b8189c45277cbbe422312f4b3eee29b]) (by decide+kernel)
def stopd6_29:=stops 32 [0x648e8700d078ac9c695e6048ea3081fec80335a43e53b80f161bbf4601272089c2720cf4306d8629f2ec84a3f0c88aa14d8449f20cf430918569f2e802534fb20e8f1133e4ce6f8690545d7cea2609d9aefc73c1a0873ed96c1871557511a61f0de021cfdb]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 75 1244 [0x1e1e115641e6cbdd56ad55a37ed384462cd984598c4bc929a20f9c50ff603581117a22878c43ca22fa03787158e6dba58cc45258b368a84e5e3968967d1406e08a25e8a03719f64312]) (by decide+kernel)
def stopd6_30:=stops 32 [0x90b08b4dd0c38ecb68879d833962248651f1a365d0c1aae3e75f5d0c89c75fb3c157490dc163755f8e7808eb2336a0c556aba898ff05b66822d977c35b17961f089708045b408970806700111a3f0e9055e1e234acd61b035b45308f7]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 54 1262 [0x16229dc2b70a1770ac80de24562f18890b11b890a429c5e3512019c214b229c48558e7398ee910a2f014e0baf56bd42cd940378cf55c1429a56]) (by decide+kernel)
def stopd6_31:=stops 32 [0x898fa28a845cae59749c58f9a3b0b159ea27b3b44d20c7c9c55f2c52fa676c44b55d1c1703e4238db0ca251f0f90ccb6f9b44176c0641f65b44176a3e40ec3b16ba2eac7c6bd85f66ba1aae2271d39170d15d34b0dc1c708bb21822e434fdd]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 27 1263 [0x282028201e28011dd0a035827f827f1a89fa0a060a040a2811614042e9140414513ec175fa816bd2]) (by decide+kernel)
def stopd6_32:=stops 32 [0xec1823dab289c77800347e5908f1dd0de3e1f96471cd2aea261b2b16cb0c482da60117c3e0f8cdb05c4d6cabdb2c3156f83f14dc0788d29f849222c30380f13e89c3247070f163024703fd400c1791f09c505580d2421f3992986da3e94dc87843e3ed12997d29b0ad6ba4a6111f4ba448c2b4ff5]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 86 1285 [0x4b1cd3629b09c650cca6c24501bc309509809a89948ea189c599a4d9490c4806e0a991942d44b322e9ac9349a69666d35d26f4e56a809f6411946251e51f29d3d4fb948ca94ebd84462529174879b743f1f7e6cde336ded1bb350a823eb32]) (by decide+kernel)
def stopd6_33:=stops 32 [0x2273a1f2d745d4030112ae04187400bbb2ea263bc023d861b5064b362e8479ce804468fa2a11e4868831ccad55138af00068fa0616308f3e154022347e197c0011ed0aadc1736ac958bb243120bd45138ef00068fcb21823fe1f0ba011386466dc17172c957b7240062adf0697d1]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 177 1150 [0x52304f304f104f0052204b8051f051c04b704b405210520051f051e051d051c2189ee09d009a009764a241028d02858279025c828d8280de33146413c412e014681464a6240827998c501b8146013981338145c1458945140512050f050b051804f4051504f304f0051704b5051304b404b7051605150511251450144c14402,0xc50e048505280525051a0512050d2514b013d414ac12e4145cde98a4e0a320a180a27a025c0296028a560b0c501bc1490143c944fa04bf0514a894514a414a812f814a413e412f414a001bc97189f009780a4e0a5063149c01b8a62928292029182740268029102930290928a3c0a160a4a6314641480a628e8279826798c524,0x21898a0a644a0378289fe098c091c0a620a604a27e826202460297827d826082438297028a5a0a2b36627e026106f4]) (by decide+kernel)
def stopd6_34:=stops 32 [0x11315e0486caa898af01636557cca263afd9e1f1575f32898ebf6781a55d7ec86f1f0f97780bba5f1c734975e6fe1188548987d80f9179648986409a4cf804440e7c3ac3a47cd15a6961a830e39ce9f011e3468baf42f2700446870539d]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 90 1278 [0xb4e5962a094c5402514e414e414e014fc14f894538053d198a6e0a6e33945392514e014e414e09629e029d829b829d029b829c829b8cc53705380537198a6c4b2fb145353d8a6800d66748a640a2b397f628a06364b31404f62e8480b80a29692bfff75a650170016814c8dc9945350534122a9405a05001ba77a453308501bc,0x9598]) (by decide+kernel)
def stopd6_35:=stops 32 [0x9171f44ac6dd3bbc0088ae4f87445c23d17430e0a41f2176a444d89a42ed8fb62075223b10bb3e1d2690c81750bb43fc081d175104585d9f07430e39619f1747054899d0f92ba88d05d9f0e8691545de0cdac6c2ea694ef02742eed743555c111a3e1d0c2eedd]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 68 1346 [0x765871524053b01bc0170017006280dc5318b3f611662b394998a2b3156228acda22844232844a5cca4311456728445664cc568bc6622b314a2d18890a1114b53a]) (by decide+kernel)
def stopd6_36:=stops 5 [0x5053841a981155779196f]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 3 1092 [0x12f2e5]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))++(((stopd6_9++stopd6_10)++(stopd6_11++stopd6_12))++((stopd6_13++stopd6_14)++(stopd6_15++(stopd6_16++stopd6_17)))))++((((stopd6_18++stopd6_19)++(stopd6_20++stopd6_21))++((stopd6_22++stopd6_23)++(stopd6_24++(stopd6_25++stopd6_26))))++(((stopd6_27++stopd6_28)++(stopd6_29++(stopd6_30++stopd6_31)))++((stopd6_32++stopd6_33)++(stopd6_34++(stopd6_35++stopd6_36))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8)))) (LA (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 stopl6_12)) (LA (LA stopl6_13 stopl6_14) (LA stopl6_15 (LA stopl6_16 stopl6_17))))) (LA (LA (LA (LA stopl6_18 stopl6_19) (LA stopl6_20 stopl6_21)) (LA (LA stopl6_22 stopl6_23) (LA stopl6_24 (LA stopl6_25 stopl6_26)))) (LA (LA (LA stopl6_27 stopl6_28) (LA stopl6_29 (LA stopl6_30 stopl6_31))) (LA (LA stopl6_32 stopl6_33) (LA stopl6_34 (LA stopl6_35 stopl6_36))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 32 [0x91f46231094fb688fd6f4591fc8fce26f289de20a5fa51a14e8fe112c20cdc335708bdc00e6eb48545774571fc54562ef23a3f9d99646f0014ec28d1514ee14e7f9d991fadf23617ca2e20a3efae145853a1fe20a5f5002aebdde000a7507c3c0015f10ffd]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 69 1092 [0x1de9c7c8397f26f2f93e7f8d8f3ff63da3ff542d938b68f745da3c2360ab90716d64ff9d5b163fcec7b0bc7178fea71fc6a1757e71ed1f1c584738b2]) (by decide+kernel)
def stopd7_1:=stops 32 [0x142237b66f27f20e6e19d5ce3939d9c23b98a707447750a7502509ee00e277c408bec12fef0004fb1e00b814e7c7d7c0041cf5f0006307ebaf00082c43e1e003014e7c30400924e924a92464213242fd]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 101 1097 [0x763d93bb8fb76fdcdf9844d68f2b44941118bb6cf3b007a17f7e5ed176cedc227178c463c629167310168c887b727723887b8fb8f510e49ca3ca393c4cbf0f9fde732f19a3f39f21e625ef9c1907c9df3f9c3917cdcb3878e6c87]) (by decide+kernel)
def stopd7_2:=stops 32 [0x222c0f53e7762721030e8fe48285858a95df5445f6219c51fc02c4f788117d880a742c4248b68fe14e5120014710f9ded22ca7f00a3e9dc1494a1417f09938cde1cacff735f58ddc237bd0a2415710fbeb430e8a07f928870f9bc10c3a3f929c9446070fef]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 72 1121 [0x22312f3c63f8a3ba69be28846c512f3b6cf0895a5f55fddbb4c956de2cdd94599c42291a8947766f1d9a47da78e49ca3c8a251cadc7524422431b47cd9d]) (by decide+kernel)
def stopd7_3:=stops 32 [0x3e0020e7af80033ae8461214c040a80314b0118487300026e21f015abebc00112c7800833f7800335f088497f148e87305280056a91029d8d88b452fd0014e8ff10b5d7ed245742858ff]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 101 1134 [0x22ef1c445ddb53188bc73116ed8a3e8bc70fae46f938e716f118b04dbdd62ecf393acc83944838c63a72f165e612eec51efca2e994dbd388befce22ddb471716512f18f636ebdefe3911490b9ad1d5e39791b1442d526c46e2e2e3fdf56]) (by decide+kernel)
def stopd7_4:=stops 32 [0x224bd6f5911fd9cc7bca308ba7dd59cc7f9437e9dcaed327f25a3ff60a54de20a9dc005eb672bb048fc926f0008294fb39e58fe6c640a4ad1dcc1c502f5b78df966ee1723fc1180dd3e7d509fc314d1020569f7d6893cbf9067e18232f9057e483443e5f0030eff]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 84 1141 [0x6e1cd15dc3bbbbcbea1cd7736ceeeea983917423f12d511f8d653639595ecb11f434c4657a23e86aa2bb2ec4fd26aebaceb46ca75e908f808f60c6ccfdfa9ebe3ee4ab7a23d8efdf5985d88f467c4791388f44788f2472]) (by decide+kernel)
def stopd7_5:=stops 32 [0x50347f20cf43186ba20a4303821f3ed040817a9bd82004be4e4aed0fc82af0019a7ba08c187bc00528e3e6d6774dd9d55717f4187b8738e5d59dc7ecea5f9371fc9a97e4cc7fa417a9bc3743ad7d9311ffd0dfa770bd40a558ef]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 90 1151 [0x259f2ce1fd4fec7bbf8a3edb2c6a3fa5f1c65cb6c7e5846de3f698c6d9a2d3cc8a54bc8c7a2363847dcd4fce015062b66db1d85a787b17a2b49e1ed1f9fbbd83da5a72d38fac7d5dc515df516ddb2ce8d]) (by decide+kernel)
def stopd7_6:=stops 32 [0x9433fca097e4fc7f27a2fea20c708838121660828cb4418e710099e5770af0fe115dc5286f50015ec1c612677012141f7a863884afb2763f904fc3082a5f21d40ad4fe1b6df4833f0c61af8828447f001b6afa419f863030fdf]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 67 1154 [0x1de5a66ea4ad58dec608da3eb62d4dd493ab5807d23bae8b20891b8b8eddb1fa9d34edea84da7aa28fe28f8e2cd3fda5283eb17671c3a7209f4bd28f]) (by decide+kernel)
def stopd7_7:=stops 32 [0x23061f70018638fbaca68fe52c5fa4186bbca48ffe830d779470cf63f983ba4df2830d771e50fe082658f011c63624c9c186c307494521660804c0450a000c36ee60e15e867b4fe7184830d830704a0f81d30c34ee60e236ef]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 71 1160 [0x647f274be3845d017c8e1c5d5c9d0f6f2d38eec7d453714d15df3ff37274622bbac716dcbd374a3bbacbce4d577d49dd5d36c2e2f3e7b5b39b8babe7]) (by decide+kernel)
def stopd7_8:=stops 32 [0x16303d58498142236a10a0a9bc74d3b8811b287dbe54c7fec236b7b3e87f100981da236b7a9087f14a17e8e9857a19f53f825ee3a72141f0236212beca88fe98882c123f4c433a0917ca301165de26e212beca787f08961056e0032d70c308f7]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 51 1164 [0x2891a4314fcbbe7b67f75869fa9a6e68ae9b9bfffe71659c2246eefa87d750fa9b9a1c8524f8a4e8b1fdd]) (by decide+kernel)
def stopd7_9:=stops 32 [0x2637a8295560e30933e800412ea139d4e2124fe001583e770ed52147f7c0041cf5f0006907ebaf0006ba83e1b057aa4056abe870add00212a0f9f4222c4388493f80044927cee1091d1c00cfe8588710927f000891cff7]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 89 1157 [0x1288ce6b33584a104a00d765dd8e25019d9af4bbefc49c1d8934304b14b3126c1624c8cd92449f19893c7b31324893a67125c4e24e11e24d82c498049719a405804960dd927397c49a0dc4990495049833b348b8b125c0f9c92403d23c496049505b30f9cad8f62f8b4fd374d9776c5f]) (by decide+kernel)
def stopd7_10:=stops 32 [0x1a18156a1be840a05697f38a2539860715be8286f6d029fc56543148d1dc225c20e6e19d5ce3939d9c23831dcc534007283f756c15ea0415a9ee00e2b78450bec1057a3f9638cde0a933b8838cde09633b9c61298a0ffd]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 88 1186 [0x766e0d9c776ccc22ed9d9bbb1cacce3bb688bb6276d634be1138d93e3148da2351b2c6c5f9ce02f86f9f991c6dec60e6ed1ce5f237cdb3900be732fcf608bb628f676dee6926bbae72b4b6]) (by decide+kernel)
def stopd7_11:=stops 32 [0xb15dc2285f6202bd1fd630904eb022565858c2416aa0f9f5621209547f16750dd47953b8b3a85fb287951fc0051a83e1e000af52928a2c5772cc10a177da95747fa0c08999ed83007660264e337a92b03959fee6beb17b9208a0ffb]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 67 1197 [0x88453ddd4d9fe7773bacccef75db001659d8f9cdec02f8ee7955f3d805f23a64bbacb1f3e776c51860f597bb6170bb66edb3ecddb046ced44a3bb6]) (by decide+kernel)
def stopd7_12:=stops 32 [0x33ae8461214c0095b6023090e507c116afaf00044b1e0020cfde000cd7c22125fc523a1cc1460015e45a7c361415abf40057a3fea60440cf6a9803d30b03d5824142c2c54aefa942fb10a46ff]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 96 1198 [0x63863116ed93c7b0b8776c2e2f3a74a9b6b17679ccedb397c597e598bbb044b27bf08d95ea36189748befc622ee368f9c5c587773d8bfee6e2f9135b3abfb97c8dc85ea487b71c5c5fb80fa3babbae7ce11277535dd4de]) (by decide+kernel)
def stopd7_13:=stops 32 [0x9653fcb185f1d504ace419b866ae117b801cdd6910caeed063f90cac5de584ff2be25742fd03155036d8246a1be8fc97f08961067e18232f9067e19af8408767b08961057e48332f9067e19af9218cf6f800839e8614a0fdd]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 83 1200 [0xad3f78e3fd4f6c7e8b1f657f63845570f6b27140513d169d3171c9b263d9226ced2a6c9936661176bd3eed304bb1c62ed89985dbb6679f76cf1174fec47d2ceed93bbc642eeda3e98b]) (by decide+kernel)
def stopd7_14:=stops 32 [0x26d3e9067a18ee8e9010f9f53e53f2d957c827e195f087f86b8e4fb415f7800829f6c1c21140141d1c005b297de001cd76922c438848af825ae1c2d0aa3e41978669e1177801cdb4e26f000875cfe7]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 144 1204 [0x203391138d501a0c66926f28a36967edbdb19d4fb8cf26dea7af8fca2bdb224a6b4ced8d127db6028801e98c629dd947deff1abeedc7c76649cbd8fc9aa394426165ed3ca28fb1eae0e5e4b56fd8f162d5c99807a107310bf45c7807e2a0289eb7eae7abecccfd8f766e3ddfb171e49527778fd8f3698b3638439b9eacb363fd,0xb42c5dcdeccbd662cbdf6a7afa692]) (by decide+kernel)
def stopd7_15:=stops 32 [0x1a4430058a3478fe2068ff7417f209f8657dfec21fe162313db01935bda2c3f68d1934ded161628fca75a2505864d37ca0b15dca7c7f2031935bcbb47f68727fb0b12615fda421009fb44620117e4056b7d1874fe419f869010fdf]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 71 1145 [0x12c516dbb28ba6a8ffef93dd55ddd56500a8744be15944be3dd7ca80923bf7141d5ed2ad87c72cc8a12f44eef189767b4f18978478a25d1e8972124fa242168e49225c003c95e25e8519579f57450978332]) (by decide+kernel)
def stopd7_16:=stops 32 [0x349734bab9a551f5a32eae2c80fcdad137442e755139b4b2204108e8acd3e96384497112de021a4d3ff62035be5b47f20338b7cb58264044c292d2099011caa7fa0bd904fc31be322113d9beb04deff64c23229fcdf480d6f9677f]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 59 1215 [0x2fbfd458b188475162c8621135d2b45143fa8448d74517987662aa9cd145755163bb696efacabb174e3f57550aa9c5bb]) (by decide+kernel)
def stopd7_17:=stops 32 [0x62fe389ad7d6971fc49d0d2cbb53f4ad1fdb402efa813abda21d14f9f6f97902dd2c92ee1fea16387cde00f72fd2c9fc8a5008d001950fc78009ad3b4f0461529542f3416ea3e800550fb94f17ea7d0c1a8aecba87d0ef63a1eec15b6950fdd]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 67 1218 [0x5962efbd9d362bb67438a6f98b6a887c84463ec9b16c1dd362dbd964ca2ad9d342268c65c9aed8514db045525458b0894a2c80703bf201c0]) (by decide+kernel)
def stopd7_18:=stops 32 [0x2c5bc01c185f9f7798313021fda077a63e3f2fe3f86fa7ed0dfec17e9fda107a5d0df2fce25f0ef63e1eec15b04d0fafcbe805f9c4fe1be9eb4097575a69b4691c0897b46832fe112c20cfc30465f20cfc30c55f1d5021f7d699026b08ff]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 80 1223 [0x793f637bd284cf006b1dd95fa31b9edd95fa5626786b1b9edab1655ac6ba2d7dab1badb5f6b51338b5b8be959bea26700c4cd04cc006b1de55426619e5b4a6f6a7fd56b6345bbf53fcefae83fffa5fedb2f3b6]) (by decide+kernel)
def stopd7_19:=stops 32 [0xb6d1dc37d97b440a9e1becbda2cf105b6e8f878217403e6f0df2de5344af402fd261c3f9066e19ab8460c6ee382fdbaba3650bf50017f4ee102fd0d947fa4854c00ddcb2066b54c00bdc43a6d729074c2fd779853f]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 62 1232 [0x6a6f9cdf508a44dc62b13716d17103cf9736884dcb24b39f2f114436b0bc6ffec11b07b217401e84855583dbdb4fcdec9f4f8473e75b4fe5]) (by decide+kernel)
def stopd7_20:=stops 32 [0x98f2082fe9fc37d3f68312f86fa7ad0725d0df4dda524ae1be5e86ea5d0ef40c7e635166da22f86fb3768a995c37d5b8068cae1beabcb34f1276880f87c0293a7798b4087e203bd8fbc10846c989207bb056da32f86fb3768a995c37cdb8010d0fd7]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 73 1242 [0x16f7d6c6e6fad8be6fee2ed6179e50b23701acefc07005e33068070154fabaf7fa9c738b48e7066fae7d75088c406b219b9478aa16454d77e03802c954f8bc6038049f178f5372ce957ffa8b]) (by decide+kernel)
def stopd7_21:=stops 32 [0x340ef62ed87d5ab9d2b1095a387ba800adb43e57209b868495c3a5370c12ae1beadc0346af084105fd5dc37d5b8068d5e11170c087c3c18d3aaee1becd5a1d5003a644f9d4306fa3e1d21f904077b1f0f750015b687cbe1be9fb408df]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 165 1246 [0x83efcad9488b97180545b390890b626a557b63b0b8f31d6ada2f989ad1f3968eb62feaa9a262b6b425583974dbdc06c123abdd49130301b07baac02f9ee5928ea0360513005415805f278a8fcfddec1f21dffd83dac2cd953c72801611c4dc220358056046f4d9e3200a8b7666ecb5066f65e6b5b53b51ec5e5adb9da2f378f6,0x43002c2e880d6134a445815859c9a3328a3f1b2c722e4d633645e32d8ea4538cb626914cb978]) (by decide+kernel)
def stopd7_22:=stops 32 [0x9a349a157e67d1f16355e675266d26649a4cba5f78d03bd8fb5095f9950f763ee8aa43ddafbc15b50963ed909d6fb40ef53e2b61ee97c3bda7d0fb49934ae1be9fb41034be1be5fd057c844ae877b170f760adb4547c570c1be90020d0f97]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 79 1278 [0x96558dc51261a9491bb6480fe3e48b28e155901c0b32807f019b80fe59958451ba0346e03f86f2e3b8ea571c7a8bc61146aa5061137c7c154bb1d719bf44e9a01fc37352899fc407000cd3380fe7ffdb08dd5458c0703180e01c956efed8fbf]) (by decide+kernel)
def stopd7_23:=stops 32 [0x58bbd37bfbd24fea98010377f48b13faa60010bdde08b016a7cfa252e937bfbca4fe013377ed613fb680106908327747cde4b28fa5902c74c820cfbb44351aff35a1f963f34df2847d1de6ad8c621dec9a947cb7d579a726934adf]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 60 1283 [0x28f8a3da3a7d3f9ddb3a112f78bd6f737b7b9070891aea443e423e2089444844a2243cbeb1c7403f86e03f811237392a5b0bb0bb0b]) (by decide+kernel)
def stopd7_24:=stops 32 [0x23021d849bbbfcc62f70039babc00419fbc00196fd84634001e54fef003f6117f7800637b780072beaa600b0ddd35cbbd6f4611fa2f8bef04a51859fb645f6bea98017bd80b55fa252a16ef]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 126 1294 [0x411689074f93309017c24f9320288bcb20361ee5e11759da5880be13a1edc918a200f4eff99643fb8e597c60c5ec1128bb969e3262ec3138abba2fdcbf5c88ff318fe9790fe568e51f7a8c774049005f3dee6e5f2372b47f718dbf83caaf6c8473cb4f1cb2f8fc9f969e3f2bcba7c9a46557f1453f9372]) (by decide+kernel)
def stopd7_25:=stops 32 [0x2f68fc03c6ce2025fcb2813a56f17b65a99809b6de6426ca1b2a79b0f1f36d05ede0020cfde000cd7de0008dedb0e1a75fa0115d0d32bf881a3fdd02fe419b865af6118d8d8794fb80b010ff3]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 102 1308 [0x52d359498a5a4b0629619c98a562be8f6f6b9ddd65d7514a814a84faaafb8dde314a44eee5b53c629411eae2ed1fadb4e29491e29411c5272c1f07955c52703d85c716d9c940e5f7e293058ca29fc64e5f7e2928451745fb8a460a4000be0a400a4800be1c45260525238a440a483594912f017c2]) (by decide+kernel)
def stopd7_26:=stops 32 [0x2027ee9bd1852f45f7893c4a47451bc5ed97880a656f17b65e202c1d13def01263e67429442b2fc5ed822f1034a0b7904bc33c49e005ed1784418b78e3b5e524080a047a5bc7356d58b785a9dafcef2526f17b4fc4053fbc2c98fef]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 70 1291 [0x2979eb71d314bcf4bb757452d25d5f47d73bba93d452e052e1d8a5c5a297128b6edc64fc29692e51ffce9bf852c352f9bfbc29591f52f0aaf8d8bef7d73fbeb9e5f575d]) (by decide+kernel)
def stopd7_27:=stops 32 [0x668e11810ec24c18b9c00e6caf001065ef000669ef000463c0031b7bc00399b449d032ff410a89b14080855881135e8de0133670874ec10ab7a178fe710926f0008214fb3a168fe5c6811bd0a58856f05ecfaf]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 154 1328 [0x4f5897c4953f48ba4e378c59fec5df5d6f269e5137d117dc8c4a25a4f27406c3de7f12500be0c4593a52e11289b2f8e9e3189c4da62da25e3fa79a5e43f91b1ca3ee02485f9f9b97c8dc8d4ff7188b8bc9aa9bce29bb8554ddc46c9845537c62e777d56114958a68aabad364e38be937679611349fa46aa2ba6ee08845d844a5,0x18c00b062ea4658bc845d48c7]) (by decide+kernel)
def stopd7_28:=stops 32 [0x2594c8ffd9400e3338c5e608727ab22c70f9bc964811c2a1fc23831dd423831934008a55b4230633ea05801e4c7e650e966a182d550304426ea18297436550b6323e2f1eaa521b29f50bd37824cd9d0b4b7cd9842b2f2e33f946f0040214fa7]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 79 1343 [0x74d8bb175b26c6c527eadd174d9b934ab9ca2550f61514f1a2a291eced90aa763bbee68a881a2a182c54405430d76de56de57d27dc69fd752a9971abd8e71499bd1345555377001603150874a5e3]) (by decide+kernel)
def stopd7_29:=stops 32 [0x419f8608cbe419f8618cbe118307323e7d088308a51fe9045771cc9ba92ca046f0039ac8f9d552005dcb2094ade24e4c687e3992f5104c68de002d591f3aaa400bb9fb90dca043a805de202d591f76b674372a1070a8de11bb8e6498ff5]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 95 1290 [0xa727852905162c29c1e14a0145417614dcf271450b0a6c7a3c51305d85353c293828906b0a687838a2247745442d9dd150cb278a1a07588a9c6755d1538ce2e7c6ee7745ce28a182aa9bba6eeb4738a900a9e0a9c0a9a0a960a9278547054c054b3c2a306e2a402a502a482a382a402a386e2a3029984e8757d]) (by decide+kernel)
def stopd7_30:=stops 32 [0x74a7e183b10be08f363e994839b8664dae0118d20810eaee3c6c9bab4ba770ab64dd52b45dc835b800ceaeff324a64118003ca30f8eef800839abe000ceaaf80023810ec24c6e183991f9d42306114a80347a77463445708ff]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 123 1303 [0x2ab828a421b155c6ed95c38a3e1be62ab6154414fc1478b0aa00a7c0a3a0b15583628aa858555038a7a3a290029e028e0291961550017c148c0f2e3154c1544177451b2caf8c5520550058a3459e0a54bec5e2a98f050aa45853b083b386287f599b86297faec7ddcc02f81ed1f1544771540b178a7413a5ee80be7bce3bb1dd,0x54d9a154c150814981fec2a902a0829282918e8a800a440fe2ab82aa8]) (by decide+kernel)
def stopd7_31:=stops 32 [0x3fdea5fc827e195f7fb087fec189eda9ca8d7752d1fa958be1e6a93ba96a7ea57b12f879b52a0a151a77b5b137e62ee003ccf1f670d31fc7fd3b939b1fe625eddc06c6ce54681e779771ff1fc9cd1fec4bd3f874ab784183b0fd7]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 47 1368 [0x6aaab9149eaa7aa6aaee68455969caa87955c95b046daba9589502447fe687543ab2aa1c0ae039a1d5]) (by decide+kernel)
def stopd7_32:=stops 32 [0x8f1f33c20d34ee1d29b860de4ae4e65084bd3bea5ec827e18df0d9089ecb9d523b939b1fe625e1b2c0d32ee02f3677fb12f4fe1d2ade1060b570e94fc3052fde64252f0d93e37bc5e28ee00f2e72e7bcbbcdc89b70e5b126d47fd8256fb]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 55 1368 [0x22a84553439aa809a2b2e3578f54d5426aa6aa2ae9287089a1c55d2508aa6db15749558ab82b28ab62b2aaa875495543e335577]) (by decide+kernel)
def stopd7_33:=stops 32 [0x119c7f6ab433d47cadd0ad55f6a9434aea32a074860a1fe5093b874a6e182a92b895942d49dc3a53f0c14097c3a4bf1018297d020817f4ff6a1205fd323b21c40ed849dc3a53d0c11c8ba1d2c9c304d1c2340061e3ee7843fef7]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 66 1374 [0x31844a241194238c22431cda358cd34b5efdffeb28736c9faca9fa846636561c9e6a575822bd343ea2c1844d28e3978c00b06269c65e4d2f8f93405f3dd5]) (by decide+kernel)
def stopd7_34:=stops 32 [0x1d2dba33a774656074b1aad867ac5cadd856ad5daa54182699543a59b860b5712740c074b370c15ae20f3a060884a17f2f14ef376aba96a6ea5655c4426079a98a3b874b350c16aa8182210e3eead5e2fa34a6ed5a88ce1d2bf]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 54 1384 [0x3dffe30188208944823284598448626fcdaf45af7faea1d5d45bbeae4f9439b64fd5a211b2bcaae1cdd4ac2f5d5587e3]) (by decide+kernel)
def stopd7_35:=stops 32 [0x24c18b9c00e6caf001066ef00066aef000463a18ddc72f50081b3fa4589dc0086ce10e9daf226fd320e212bc80537a9dce9ce700bba04107f897a643b847065e6800979e3e676af1af083a5ab4fb7]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 158 1373 [0x8af04a0c5770575318bba6d3c64c576057405ba68ae40fc7f4f8e68fc57707f15d87638ae6279bef3f8fbb87f79fc7c5751dc5741d8fee1e7e68bab8ae60774d15c81456f2d5897455438aad571838aad2e8acd58754554d2669a2aae66ac9c734556c4f18ae21a2b812dc1c56f099a2b796abf737c4cd8ea9beeac73562692b,0x75a6c9d38e2bd86866c55697457e057d057c057a1d15ec75b1c57a1d15e015c001249ffbcaae2bc8e]) (by decide+kernel)
def stopd7_36:=stops 32 [0x23d88f86d9834d9dc3b4f2e704d629dd320229347d08c18bbc0023093e67e48fdc32708a0030724fb7ce187f0008724fb3b1c84e0a0253347f12740cdd0b53b8840d9d0bd0209cd440c1179425e4e68ee112c20c9c3347086017821cfe7]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 123 1329 [0x62c48a8b102a1c58715775f68d4f556c7d1a9aaac757dd5762c312c18b0a1a2c202c318e98b0a1b1c5840df735ded160c345832d36c1d51558c5d0e2ba293a6c70ee8ade5a9e1dd3499a2c10e8afc53974c5811d15f4972db2e5c5801d15f057a62c102c082c002bf8e8af44715e415c44f75a3ffb8af43b1c57f0d962fb989d,0x30b12595162077161cb]) (by decide+kernel)
def stopd7_37:=stops 32 [0x4e28fec1002de5103cc7fd7759f07c23f9daa3b844b841c9c33a3bfc611d9dfe318ece29c1c79b940366ce3fe4ef30e0008f04ba732b05bd52eefcefee016f2f14ee0013674c5dcf069a40013599f339ec4f7]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 118 1418 [0x37566fbdf4dd8db7734d9b0cd1953be56ea51befe34e26e54fcb48aaaf2d62ab6946b45508a79a112f78846db7b4313622a95bce02f9116fe81967971157548d11540821dcd3700d1aaea9a0558681561aa96739cab940ab0c6aa1c0ab15566aaee68736055801e8abb9aab44aa6a61d6259]) (by decide+kernel)
def stopd7_38:=stops 32 [0x7c0019d35f00047021d8498ec3053408d001838f2736ce497f20cfc30465f20cfc30c65f08c182981cbf5fd611033780f478f99c49ca950fc02c66710318d611c1851a00146acf68f043e6f00a6abbce387ea6a99774af7f]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 122 1419 [0x29e3862ce02cd06d357852a3abe2f34bc59d214a1670363e737766f3ab0953b371d5165c2f9b83ce02f8afbf8be2cd86e2cd06c7f73639249bee4d29ebd534a26cabb2a9b2a593655d974d958f657d657dfc613655f2a54d32954d3666b68db4955579e95b2935dd5166436de7345992dc7543a7ab6fb12aaddcd0fe]) (by decide+kernel)
def stopd7_39:=stops 32 [0x9cf139a1e8475272c0475627fe9011bc008eb776b7204d6a8c7e3fa199391b3844b841cbc33a7e4680385e77f59e0810e7c257a1f08b7844b841cbc33a7e4680387677f59260466f012861f59df00103c293ad]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 83 1435 [0x4e2e715dce2d202d1868b42632e91690366979b49a46d2691b48b461b2c98f1752a2d002d11e34e2638b3c5b6ea95b71352a697cea4d089e49a313e9345a10d974fb8b400b3e5b3707d2b6c59e0dce812714f429f1a9f9c05f3de54f8b3a14b955]) (by decide+kernel)
def stopd7_40:=stops 32 [0x7c3327c9e76c4ec8fe67ea90ee08825c33f6c9ce01978220953e33f4fe75c3505ca4ea8044f48b0bf800b95142f54ef6937aa6006ef993cc1365e700172cbcbd44f8105c9f05ea2213041727c7e01ae53bce9a1ca90411d49d17f]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 38 1445 [0x1e4f9c23a8c423e18e438777f07743bb1ede0e60fa93b847c110e41ddc3ebe37]) (by decide+kernel)
def stopd7_41:=stops 32 [0x76a5f813f1cf41f14bf923fc8c70c9c22800c6de113d22c4fefe777dc0026c7d4ef8a4d07a42609b1f53802bdf2643f00616d9df17e09afd277c4ee8feef72ff6c9ce0092d93b5e93e42132ff47e01aed3bbe60af]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 46 1449 [0x78a5da1118ea71c6ae51752256f9379366fd69bb4dea5158ea115405d00bf09502d00e28aaea11f04485]) (by decide+kernel)
def stopd7_42:=stops 32 [0xa48fd830b2065fe91623f10c1800c10e997871a3dbca47efa700cdcb31d1467e2729690c1801979667e51331bb065ea99bbe9df6e01979663a57e09331b9667e0b32b77c54eaf]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 116 1457 [0x7a63abaaea1138f99f8838be18ea2baa87288944fadc8eae93a5e08eaef51268ea1e62d1d4393a52c80ad2dc3844a22eb9f13a5ed7ca815a6a1dd76e21c0ad3502b4d43e6191d40568e2ceb902b4cbb02b4872c187088c40ad1557c5abbc4eeaefafb528eb977]) (by decide+kernel)
def stopd7_43:=stops 32 [0x4e9b1fb3b7bc885401b05b3b218247edb1366088732bb876826c7cce8328fc40d941832f1034a082569a89f867cc3d904979d4b10d5938460c65e29400732d0c87df4e01832f08831093502cc9f807c58faf]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 124 1460 [0x2c1289d45d52a3a871750745cc1d745cc1dd7ceeef85bd25abf85bc29cb174cd45d0058ba43a2e782ea16e2e582e982e902e702e205a969d45e2e702e89a8b88785ca05d005cf05ce05c30b52a06bc2e710ed170c16ecd45cd1da06bc0361e296efc52d5fc2e602e582e51aba2e59e1720d74aa1720f3a2e51ed5dc38b8216be,0xebc75926b1cb926bd1760545d835344434c38bae0bac4c45d5]) (by decide+kernel)
def stopd7_44:=stops 32 [0x22b7ca18d00a0acec1b36f10149e3088fe31831e8b30114e9632026f1129804706147028d20059d9e933b8074ecf28a363e779e14c8fcdac9bc225c20e4e1813a3ca5677f8c23b3bfc631d9c538397940022cd93e7]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 97 1460 [0x5d905da3c2e71a8bb40b9a67145cc1d172cf3a2e51a8b920bb4785c835171c75dd5171876aee2e282ee1a978b883ba80be0b86671770745c205c105c013ea2df8eea2df01d43ea6c5db2523aad555c5bd0dd3545da352176423700d2a2ed1a8bb210bb23a46e2aa22e95176474b3b3f4ae52d52226952]) (by decide+kernel)
def stopd7_45:=stops 32 [0x1b0e1695fa011653fbc00419fbc00196f84aa86a00290a7f7801fb08bfbc0031bdba1cbf400aeb3b8c184bb7df49d90e27f00097bbc0412a12e7cfbaa7953fb2292fe4c6471c3410265a646803818d93e7]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 93 1451 [0x5c58bca07b4aaf1dd80166374b617901788774c1e300a857b13178c1784162ef06caafee2ee91deaa4ff4bc5e41eaa178cb471780f7b4737c69b97c5e20dc5e12d1f38bbe0b8bb0bc00bbe0bbc585dd2def9f39ae9b9ede176c9646c8d9790bb43a2e89a91b017c2]) (by decide+kernel)
def stopd7_46:=stops 32 [0x59822d33787d9c63f042b2cee718498fc0028c7d372cc10bbee04bb7d6c338850d44592fe419f8608cbe419f8618cbe118307563e7d08830ed53f893979a3f048028f44446b100a79d3bbc00419fbc00196fbc002d210ffb]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 78 1509 [0x6cd57d76134d80b647b1b1cd089c6518a455cd4eb194d8f68ab945e21e22697d8d017cb2b9cdcd155ce29b6cd276778c229dd8bcb6a78c631e2d5ed1f1d3fd4e51e51cac1]) (by decide+kernel)
def stopd7_47:=stops 32 [0x7eabfb81b6df67ad27a4bf9067e1997c038087e3720cfc332f807030f96f70737d2752ff18230007bd84de8ff53022067bf4a99dc47263f581eac120a16162a677d4a10119ee31bf58c25702d4f9f5621253747f00146a5235c28b0ff7]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 44 1512 [0xcdd9b2f2f66ee3d8d9b2f365f8d363603606cd97f226c6cbec6e3e3172fda6cd844addb17379db53]) (by decide+kernel)
def stopd7_48:=stops 32 [0x74419784500184567dbe7c43f80044567d9d91c7f0e92dd1adaed9a17c0186ae704d9693de27b47f6c92bd2363a1d1057e0120c49f2f70021ba0227f1021ecfd627f48099f9c4249fc0021893e3b917abfe4d8acf43351f80e570fb7]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 69 1414 [0x5ee05ed0dc728bdc1b1c5ed0df7345ec1517b0540ad358f8b145b458b9400b25a7162f59676e5717a817a4769c5e717ac162f51ef68e1f3b75b17a4761b5b9777d17a4ce6d5566d39b2]) (by decide+kernel)
def stopd7_49:=stops 32 [0x217b1eb41a9418b41e943893b127f2a738b7cfb8fe35285ca9dce183b414e3ece5ca3f876ce46fc01fea7a919f86d84fb7d9f549f32fe419f8665f009021f8bc833f0ccbe0120c3e978e09f087cfa411f8048abceac221fc024047ca709f2c70fef]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 104 1513 [0x8c55639b68ee8be2785f13d9edff736db4737c2f809dc2f80df775b6a6fb3ed9edf375745f5b6fc5cf6ff3d5b6adf6ff3d597a8797ab7c053356fcbd5bf6cffed76f63d85ee1517bcf17fb617b4f55b5c9e3fe01b0f7d17bc8fcb545ef3db4a0568a93b]) (by decide+kernel)
def stopd7_50:=stops 32 [0x4ca3c04718491b4e60f5ab10d4b1b0c5b07a58da2a04d9eac42d68170b0c6f32814fca1b04be250c5d87120b31f771dd06021fe8666e61465dc83370cd5c21f3059871f3ab04007be22cfb]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 127 1522 [0xd403f1bebf8664f638b45bfb19bf9f66febecad2cf8f31597e032166f9a18c523ae7b7ed9fae57f6d756ffb8f54259b1b5cf088c752d4b508944b33f00fcb0ff1e9ed6ec2807e3b6014436dd4236f66ea31b47d3d63eda946cee01f9a9337804f09afcc9edef32cd8f31007a597e9d19b1dd]) (by decide+kernel)
def stopd7_51:=stops 32 [0x209f8637cb24bfe608c2c92fa007143e3a9067e196fe61c58f9f69144ee8da1ba9fca2c4ee3d68352831683d287127624f608775009938aee1cacdf7666ae6023dc1055b3a9234ecc70f81eb41a9418b41e946d12c4d9ef7]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 123 1538 [0x4b6a7fff6027037574dd5dd40b00196158ff1c226ea568aa9a1b4554dd4224ac0490df7d558befa80921babbee11b00a216a11d4826def5229b47d3f6318fb7aa7b6a493677ceba807e37e2202886088c5231148a7c9c5e2ab7e9ce266fbc7231cf343f6115fe42231755289c720320df5f91b3cb39]) (by decide+kernel)
def stopd7_52:=stops 32 [0xca502acbe805cf30b1c3e6f4b74ff306ad7e829fd4fe70b7802956cec968fc02e723b74dbe7ed3b89eb24823e1f5394fc4f4e25f089fcb1c6de69abfa9ca7a27a12eaeb812e6329f4c5ce2379028adc0051a0132ddc833f0cb7f33050004287cee592112bf]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 90 1557 [0x11555f578a3733d2f558c80ab15b1a11236c6c8f4ad634ecf2c0ab0dac6bd08eb2c9f456d3c60f39a4ea55dd6c110603580be94d5ed6ed0a57a95adee74acdf5f6dfa2d5fdfe3d1a6fc7a5559129d5409a00a41d2b59d0884ad6]) (by decide+kernel)
def stopd7_53:=stops 32 [0x2121f99c284b282010a79f3b9638b78fd8fe2c282da7b82809ed520034d41c4249dc4020e33e73947b9c4245fc10d5abb9c5009ccce58e30227143e0e10409cb6f115048fe70ad1666f38aed3973821594ee3b67113877f60450ff3]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 84 1563 [0x5a1f0420599ef7e35bf37df3fdc79baa3cfaa9fa937e6baae3ede3773edfbb55c7db14dd73e8aa17d976e5a7809263b7beb60d8268a1d6597ad804902dfe7aa1d5be06999f60eadfb0a1]) (by decide+kernel)
def stopd7_54:=stops 32 [0x839b867577e9d2381f6e6e71c9cece11dcc5383a337a820fd4f700715bc146087cf65887ece26f054069dce27f00099dcb1c6de493f82a41ba7c7719f3896f045901f71aa40069e9dc9153f8217d6770fb38a114028de21eb193fe80021e08ff7]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 72 1564 [0x13cbf658c8632e54f69b3fc3a846d0959db6d24e02c0ecbf2c7ed4f6753fbf044d9febc69adf34b3cdd5bfcfd7de38f54db7c7f843f501447159bf26ada1]) (by decide+kernel)
def stopd7_55:=stops 32 [0x1fac0db5020ad6f61f6bf9c49c3bc2377187cc12a5ea39fa43614ec7f0b72ee48aa04872c246182b03ed9f84c9c56f0e567fb9afa467eb1bb846f7a1815719be87e97f0fb67e7144a730c0e33782a118ffb]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 71 1570 [0xd047b47b07a70fa9a981a7168d4f98ab54fd4d24edfeb9fe9b657d56c2ab8eeab349aa1388443e4fe2389fe68459bb01a0667ff93bb01608d68bd9a7c6cdcec362013c]) (by decide+kernel)
def stopd7_56:=stops 32 [0xff118ceaf1d9432da00102eea3053398409bb849b4012023f65948189ea094f5d9486d40ad680116ac0870a3e75004368ee1aac44c7c2ed9c1af84598302347cba48a8de901353b83890016556720cdc302547cae005651dd52f3042a610ffb]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 136 1572 [0x637d9d13145157380b01ba98ac6f40d14b0659e7fa406953730737ce4ad17cdd00a573e795594dd805a352b3b91ff4a873766d129411c6adbdb9930b56f6e79dc9ab702d4b31be73fa950fe9bb32893a606b1ab6561f4c850880d60c6994b57f658b6a6ae5157da7914806e29cb34dcb9b362dbb43e5569e99b1e4693547fd4d,0x1da500b01a5]) (by decide+kernel)
def stopd7_57:=stops 32 [0x36ab138dcd204da69009c70f99cdcc5dc24dc48ec62a6e07eb81b6e056bb9849b8901373800fb64a0880a9a8006dabbbecc83730caa6126e2404ec64da9001cb77320cdc31d7043021f399369072cddc24da009011fb2ca14f5]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 164 1580 [0xc7007a7d4d18f0b74f46d518e8f53ab37efd1910190c0f19081904d6dec63601bf0d18ecb1b190018fc18f818f4546393d8ff6ad537d9b18f018ec4e28c605bb0c740c726718e00f343f518c8b7b60abd4e31b9ec63606350d01a4d46312c31a03198c1d7b1f6a69252bdea9fd18c88f18c44e317856ed17dce02f9696acb376,0x3e5cd191c778d3cdd12b5562fad4d566c7d12958ee93ab54d9b68d8c8c27b538c8c2761e8bec9c6453a21e9ed19140ff76d63e9253ec9edccd6e9e95dbd8]) (by decide+kernel)
def stopd7_58:=stops 32 [0x113abaa0ba389db8176e7070af5d5c22dd5479db5dfd50c69cae41c9c3049ba3b6cb0c3d99c83938648e8e1e2c24563024703fd99d2049b93e05020ff4f7760090107da713904dc34a4570fb38a182b14fd865260009b5cfe7]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 151 1562 [0xdc0cb00cae0cac0caa0ca801464b0631f031983298329004c83289ed3194001b8193c193819340631e9eab8132531930b0c960c944bbfd5aa01e8ad5b634a55daa32492e6c3e5807a0c920c900c421a31001f22d4b3650fb5d815a1b96adda70dbf5372e3240e1914353dff8e5cddac30f8eceb58d59b94dcaa901562b2ead5,0x7fb9632091650cc20caa00d25354636065323c66023e2ca0f01a4d698cbe7a1e32f004c031a9e8cba0ca40cb84781120a32d804c92cd8354640063405028c01b8f465a063f065903e98]) (by decide+kernel)
def stopd7_59:=stops 32 [0x682c11363e6066dc08494faeb939de25a3f8264f4fa1a2bf8e79c4de76e409b6d3fb0245429d9c46f046a6bee81c46fc0a9940a5dc3959bee5ae082ad9d494e547cce710910acea4777f9d054c773516a7201fad371a37570d5580064409397]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 131 1613 [0xe29ab4c81563607f0d153d746ab603f854d7895607f1aa7bad1b4db1a29b6ddb009e793cb9b14dd6c2865f597553d3563d50e9f43d6a6eb2955b552995aada9316ceb8da9abf977fab56d2a94f31196001aca63331efba6aea3ec5195c36054803581e0548332833201f712c919801970198c198801ac196c196819581950257,0xac3e980ec0b2e035833394d5f698cce5302341408d006]) (by decide+kernel)
def stopd7_60:=stops 32 [0x483943f4f8fcd05044d1f303412557549503948682c7cf889b04edaf981a9fbbb8495af87f97f153607eb036d4482b5bdee37c22c4ee4836d3f872a7bb95d08824103a0f9f43953ddcae844120ad6fa10ff0abd0fd]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 129 1196 [0x78cec0cea078cd400ec3319d01466e03fdb319cc6633911e0cdb3029819a4023417d06cc6740673218cd00ce4014c0ce27a280dc0ce00cde0cdc43062b3f40a61db0cda0cd8793c776c33583351a8cd20cd033f42bd6668f51434bace3db1cba7a97ab7568eecdecec708ca2d5f573ebdd62ece3845db7ab0d2b1cc6d61a54bd,0x33769e9d319dca633b804694e9e3970c66b01b33603b028]) (by decide+kernel)
def stopd7_61:=stops 32 [0x3169dc4e5969803b143ece8de3f89cade3627bf6c49ec83c227fecdc29be83d323fecdbe9bc6ed0157d54317e8348282a04692ddc9153f8beb063d7b820fb57f8103fd1b75282d0ee57f3e75de8257f439412d38b7d038be19a1cabf]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 78 1571 [0x3d8aa84537d8aadb4e2faadd014400fc140510398353452a2ea6dbd375432fa8756cefe0f4cd276dadb2bb436b6ce9be74df00b61be375906ace9a522d3aaeb6a35595580d063]) (by decide+kernel)
def stopd7_62:=stops 32 [0xff6602113f8e7eb728fe16e8fc1131f3b86ea38a3fbb08a946b7b427298f80f5e26361a960c5b07a4a304e52d6247720cdc33571c51ba88aa647f6876d6f6e31fc76f127ba1140ff5fc73cbb3bd5143f8070b9fb06ea7f46f28f7]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 105 1522 [0x29b64ead83aa687b1357aea3120efb7467b2d4ee8cf43a9dbfb6ee7ba33e833c99e1b5d5fba33e033c0df00fc014430cfa0cf82fdd4fec67b067a25c7997e9c67906783dba56d8da62913b1aef6cad2fabbf7ac7c78fea9b1ddf00f07803f05b6115beac56fda29b14d]) (by decide+kernel)
def stopd7_63:=stops 32 [0x3bb6ad08ab978c6ab7d228dcf6822b788aa9f802cdcf6a933b88aba53f945140169bb844fe59822d0a49f6fa151fd1cd82379a9a663fd8ee8ffa09951f3bd099043f0d562263fc1af845a831a4c7cba8e61de012383f138a9b03f581b6a0815a98ffb]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 68 1662 [0xe9c4229e512cf82251f13bee49f2e8475093bee680c84b9b3458f68e6ab4f69495d3f6111406b29cb5718d3569964501b8a66fb3729b7f87947b5b]) (by decide+kernel)
def stopd7_64:=stops 32 [0x2464e10afd40106d3b88a174df283d53b86690695422adf866afe8ea8fdf813fa408cde776c7d788aa8b6455a27431aca4ab41ba58fb78c68fe58efb5293b842ff6951cb1f1bc008a943e37b41468526ee776c1150850fbf]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 117 1669 [0x4bd31a4c753e31a48bfc693069103c69206911d15bee6fcd56d01a0c6eafb780f87a5e58780f86a03416f772cbd30fb750ff4a348034789e5733d53d38d1e5a7fc3f7e4e9edf6d57868c2d753da5e969e3470024834699e9e3459e3fc68c23a7f0d1627f9bfcf01240284b7fb8f563d958e9e9c85b55b78a485de9b27d4b5]) (by decide+kernel)
def stopd7_65:=stops 32 [0x148a2f70dd0887f005901f58c63ca2f710a268fe91628a11809043d631dc008487e672cb18114982c28ee41adc006747eaee85b55dc5340073ba9067e196fba1cdf6027b10bce522ea869e51408c2401bbac4fe0028d4a4614928b0ff7]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 83 1684 [0x28fdd08453f9d20a716d6c5b5b743fd687c10bb8f3fdc23aba31d5df66cfe3a728f27638467e6f1f574b576daba6db574db6a48edea6ea2a7ba1f57fef2f8f03a4eea7]) (by decide+kernel)
def stopd7_66:=stops 32 [0x83370cd5c22f70a31ccea112c20cfc30465f20cfc30c65f08c1838a1f3e844a104fc32be117f1c3f428e329dc839b8675714e0e2cdea0058580a36ee419f866be38b2beaa4b1044a2a913ca4a1dd2c50ff7]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 63 1558 [0x9e576d4e3c5b06c1edabffda5b538f6b5ae8d363a34d0ecd3beee8d321fe34d99e34d0efb8d324fd7e343031b79d36de74db7a43a9f846d21d0fe34216b0d12472]) (by decide+kernel)
def stopd7_67:=stops 32 [0x66d50011c0876370c14eea4eecdc535ab90e94650e8bb844b841cd4336a8008e043b1b86147286c72ba844b1f6e41bb866ae126c48b9c050cb1e0008c24818ddc52800e5750993ee14650224fb7]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 129 1557 [0x371a980f60eefa1c5f43d85578ffa2ca35296c5f46a415c5f438d3859dc38c583aebbd83c7c6a51dc6a433dbd570e2e2fd1a8414053005325dbc6a005b602996cb1a7c16d8d463a5b72f4c05306a2069e25ca35183511785394fc4ba350835017850d3e47b0d3a0d380d3c04222db0d8232c69d05b601e834e02dbf7200fcb76,0xe506a6298beba959c69d2c6e07299c62f1d14dec5f1a9c]) (by decide+kernel)
def stopd7_68:=stops 32 [0x1ad28dd687c9dc9e5a20edc3359dc225c20e06ab889c5c22da0c69d5702bb844b841cdc33ab849b4012043f339066e1821d81e16ae3c6dd43959bee6572491b9c0055b3abe0020e6ef80033ab9218c730896801014513b5]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 141 1703 [0x521dd46a5e5ba029091772cbd3b5d4fecdb74e5c445b7efb14d813453248844501aca60728b10270a62fa4b103941406e29a70ec6c9fa368ff8dae3ada6d39134524fed2e8b1ff12ee7ab8bee78bea795df63d5c5f6992776ef4438be93a02916fbb7b388522d1b7b21736f659f189c6d6d38becd745ff45a754d4b200f417d,0x717d165ca9c]) (by decide+kernel)
def stopd7_69:=stops 32 [0x16f1ed4135418541474588143013fa37aeef001066ef00066aef00046eef000e6eab13b80101c67cce5cabbd11a6f442abea40a12ee2252a3e67088b13f80103567cdedce8f300a0b3b88bad7003e650ff7]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 124 1680 [0xa0d783b1e35d835d1cf1fb3d38d700d6a793cd1adcb0d720d700d286a35b966fcfddf27bb61ad01ad81ad477aa4c35a0df375f6aed97fe737ddd4d00fc0144b6bf946b313e31777da78c6b223c58bebbecd8e9c6b323c6b21d8e35881b0bab8d6207e6efa2809e5b4e2eadfb5859b9fab7dbf0ab2f6da5f54f6b6c5ee517d4f6,0x3d8d7]) (by decide+kernel)
def stopd7_70:=stops 32 [0x343628cb10f5420eb58d8276028882a1064293a58c804028de416cbc675a7a8bb10fdd3194d05aac51574a1144a81438082c61274a6c16b01438b60d8b6fd4dac832f0cd3c236b14610e871f36c054ef]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 83 1718 [0xd9c39c3608f6d671b341b301b387786cd06cc06cb06c906c506ca1c36419f1b1c1b181b2c1b28f0d920d9079dc6c706c606c51de1b101b0cf3b38d880d860d842d741c6c006be06c11de1b001afc4f1af8f1b9ee8d7a7bdba35e1e8f8ff0d7678ddd1ae8f3bebcc6b92c4dfe7874fe]) (by decide+kernel)
def stopd7_71:=stops 32 [0x9aa0c2a0a3a2c40a1808f6e9607a9f031a9bc39597ee74d3c7ecb7e85080ab66d2460a174b0f81ed41354185414743434519443d43ad478216303d50923a0a160f6b04d5830a6110051cfef]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 149 1743 [0x9fea2dbd4d9f844e39f67994fbd9a4fa3ca31ec5249fc693e37369f3be5bed1cf088c4a2d128a7c8c56311f8807e2718afdbeb118aff9fb08e7e4223178f44a271c80c867937d7e590f9089673e4dca259c8748c4403f3dcdbebff37da3516fdbf9fcd3fbd95bc97f1f9e7ecf38bc40643dcc62b15fb7fcbfca7f65bf9f3b2bf,0x1bb512aeabe8e95775088a56f5155]) (by decide+kernel)
def stopd7_72:=stops 32 [0x3d050a7754b40ab09d4fa8827bac4fc274bd20b588ff44ec4ff10c7d625f10caaa19d09d575bac7edd22f85a845fdc0b53ed4fa716b13bb7597e21ba517c3d5b79067e18efba08a8f9bc827e18df16d2fee822850b6a0e822870b6a7d1ed80fb]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 67 1783 [0x56fabe8beae4ea2bb8e58a284582751722d3542971d55514d575d4dde9889b7a2a6deb1b8126fb0a4df1b1e3dbd1cdf464dbd8926f87e2db2775]) (by decide+kernel)
def stopd7_73:=stops 32 [0x22d418d26e880ff6dea9a80d14f71091c1f939dea04724f7009161f19c54d81fac0db5080ad6f621ebf850844ee39fadda3f880b746f48c10f57eb03d59dc43d5f920a16162a677d49f62123578058aee223043e7b14f588a41429dc3757f21558f7]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 61 1786 [0x852145cd87f2a11b628790c744a366a7f474f7751fa71ff5f45d5f38554231f3a11670ddbac47f846d0ba49fc2dbd7c3fd85]) (by decide+kernel)
def stopd7_74:=stops 32 [0x8bcc23923e9f378beaee1fe86a6bfa6dadf452bfba47b623c887b7754f5fc7f577477588fe19a1cac7e682c11363e6066dc20494f97492a7afee050bdc7f43f880d161dea0472547c29dac47710772bef52c47727960669063f0d55064420f9f]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 76 1789 [0x3fc2db34deaedb516dba2b335d676f3b6f515d55d1718124793e28a3800107828e000be28fc156a57be0a456827824faa469d54555db8ea2db671ddb62bbae6b4e8b8c3fc9f146ff052]) (by decide+kernel)
def stopd7_75:=stops 32 [0x19a78a60e2ccda0037501f379c6a1c797e24f011dd23dc856027b17d5dc3fd7f5454ee01236714f5dc3757f23b3bfd404f639a117f6f917e8ad3f6f94097dbdcbd37aa772255514fa782421bcd077e9fcb2cc20345bc4fb7b7785f10f50849c8fbf]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 69 1788 [0x3b013e829f3aef093ed5d6feaefbd63c555d4f35bfb61b66dd15bfecdb7d9b966e78aa8babb1ecaebdfea6ea87775738a1cdf1ff6b53fa9f83e2]) (by decide+kernel)
def stopd7_76:=stops 32 [0x3348203e34dfe410fc3558898f845a831a4dd401fedbdbf51dd238407d4e009bd1dc54d81fac0db6056a063fd8fd844fe39fadf63f85ba3f046053d54837501f01ed609ab061545851d829e9490375067e0237902c80faf]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 80 1725 [0x3187ff34af1809a3bfcd2a1e28e147b1c201c241718a38418c707054f9bf6bec7061d1c18369fcaddd4705314af1aedbc9d5743aae87f0aedaaea6a71c101c085fe78e060e0237dbfe6382038199e9f1c7f3cf4e381038085e]) (by decide+kernel)
def stopd7_77:=stops 32 [0xe029117b62c596bbc3447cd3f917a6f20cfc30465f20cfc30c65f08c1829808c1838b1f3e904fc32be117f1442c2397da2f17c3453921c045ef482050822113fa44a2d4c85f937aa4773b940c18d4f6c102efd431aff]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 55 1798 [0x197c0059e57ef1be37de35fffb5a4df6c49be353fdee6fb6a4df4b60f0fb47b7be2561366ed9ae80923b6a7e79be]) (by decide+kernel)
def stopd7_78:=stops 32 [0x1cdd4827e182cd5f1b71fdfec22fe30fb0b31c8fafaf001e2c2460a9b3f0ccbe012043f179067e1937c900487e2f08c2429808c243a31f3ebc00419fba0cb7df5e01233f7800529e001ef1c7cfaaaaaa6b7]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 78 1803 [0x1ffea3f8fdd547f4f8faa7c7d7575be75d5318db8cff753efe77527f29b59bb01a0cfe32229762fbfa7763eccbf6a797c61b53f2fde3f72f2f1f7e58d3cb9719feedd97f180b04b963f1f00f4761]) (by decide+kernel)
def stopd7_79:=stops 32 [0x16e4fc3021f378e0b75b4b047f209f860b74be36e8dc69fc833f0df96f840b747f20cfc37e5be30ff0b740457e1838f8fa1140061aa9f37904fc32be117b1c49a8fa419b860b36ae36e85ca5ddfe611bbbfcc61f70016628ff5]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 78 1805 [0x3ad0124763fbbaaab37516dba57557558e9fe77575ffeaefbc77ffabb1fdf9baaebac7f7774e3f5355d458fc63b2d63d6d80a66308f2f4a8ff68ad4a25a8c53c0530626ed15ae75775]) (by decide+kernel)
def stopd7_80:=stops 32 [0x209f8657c22f62842d3e904fc32beff6117f187d84d8a4fa886836e858286f6bb904dc305ba570058280b72000836e7c05ba3f046001728c3e77148397544341b742c1437b5bc2250825e194f0816eef]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 140 1808 [0x269eb301d0555fdf6a97a46eecd80b22b6f7d17eb3541ef0bdf47b5415eaaee6f6ca54d0c5d83faae7e2845de2e887e6aaaf5179db08ebc5d100a61aabaabaaab08ea2db1ff6d46e6ecfd3d2271740533b7a3734893a71d67e91289c4e3a945d55dd55fb8a11747f2b5d555ea29ad847501242b5d55dd65755a6eab68feefbc7,0x660]) (by decide+kernel)
def stopd7_81:=stops 32 [0x8bf426c62bc846121cc0009b22d3e01b6c0c56091b02b5be844b0833f0c3821f5f28904a21fc833f0c31af865a040a7d20cf4335d08c182980cb5000816fa7869e8deaba3f28902391c1c6469f51fd3fc21c10ff7]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 133 1816 [0x3d5450c7d55dc637155bdcfac5d9e7276dac5d9e720f5a517c6dfa8fefbd4b5e8881a0100ce17b1ee345d52f56f4bfd73eadeba156f5dd50f6372fab6746adeba556f405a3d60f6fc6d788c0ededee74fca1138faae3148fbef8bca2b1017cf7c1da36e4ef90f6b72e228b3616afb7d6b6feeaee14f96e6d5cfb60e5ed8bfd]) (by decide+kernel)
def stopd7_82:=stops 32 [0x48c70df6537508963ef4837d0ccba91bb40386f51c114305208fec27508cfa014458b483350d099543a55a800c165508a84318002fecea419e866baff908df46085b3c803af55d243980021615a7c7d20cf431dd09b1c10ff9]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 134 1830 [0x123c415041c3ad56f43c72f072e0520eac0d9f883a1cb4025075eadec7c72c0d8f8e580787b00d47a5f637e3f2a516af6c76176d42650bfd77d6d1f06ef60e1edeb31cacf598b01b457d37c452a413e8e54104842401a00e5200ce7a402d1e543807a0e5207b73950bf758bb31ca033b617f88ba3e83e718fa2fd67e541ef0bd,0x3c1c73003c05a35b3bfad1f016808380ff10556670c2]) (by decide+kernel)
def stopd7_83:=stops 32 [0x44b08281aad0644d3a030304ad3527d0d167548e1a940726ea2068f7d01415d5231c3054d81fac0d76fa112c7de906fa199752376807038fdd45044fa3c2395d68a257d0e54f770e575c1c4a2fd]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 129 1832 [0xc0e601aee6db1f7eae2c7311d1cb01cdcc639b81effc5f04240e6c0781a03303400f03400848019c1cd4f691ad4bedef428200d003f5756ade832004247bd0f1cd01ccc1751cc8019c75aadeb3019cf7a068039881e068039881e03182d5c2e02c02d1eb2a1ddd5b07945ab83dc580583d62f83dc2b9c1ee15b167360f70a9bd,0x16afdf807a431cd01cbc143c077058b8e700e660e5c0aae035803b82e7f176668e6]) (by decide+kernel)
def stopd7_84:=stops 32 [0x31be43a291f59740286f4820f0c321f209f861f94be413f0c90297cf0d3f1bd08afb4e0a113f9e1a7e37a315f7031ff02724fb462216cf5b1d78e6ba1362169f445d5d1f34fa4f2a20de8668e4fa40521e86ab1131d0bb6700c38fdd]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 98 1849 [0x2ab97f4d5a8b8e2e42844ddd80d602360bc72e9eb8e9e3974f5fda8bfd62f2f476610d9eb6aef6f58bfee6e6feb17fdcdf5379599b16ae1166cc5aa11f405a09dcdf2caae56641ecc83c05c05ab8445ab80ee332164cc5164280da33]) (by decide+kernel)
def stopd7_85:=stops 32 [0x3c00196fbc0019610f9ede0020cfde000cd7c2b53f8015d6eef003f610ff780020461f3db81844fe191f088313f145e93b8447f65f61d08061047c220c4be00d28534525d209f8637d20c527d2043abf]
set_option maxHeartbeats 0 in
theorem stopl7_85:stopL7 stopd7_85:=stopg7 (stoph 126 1857 [0x538fc6518f5e9176f7aa78e5ea728f28eb5360e3976a53bb52b1fac62e5158bb5c9b53b56ad5a078cdc5d899c5a2bd31fd48d822a93a9068c5ab5e9472f20d182b47589f7b47b4abd2d4dcbe46e568f9d526c2d5f5f0eadeb3be39611770f18bb80d61465cea12d831b7acee42e41c06e085a728b57d40583dcde5]) (by decide+kernel)
def stopd7_86:=stops 32 [0x3e0018ef214ec24cfa008d432cfaeaf800839ebe000ceba15acfa00575dd5f003f908c24df5d860a5f9001021967c3a0db6056b7d20cfc30465f001b6c1e340ab41cb4fa419f8618abe0050e59f3ebc004032cfbf]
set_option maxHeartbeats 0 in
theorem stopl7_86:stopL7 stopd7_86:=stopg7 (stoph 148 1825 [0x3ab3a3ab03a98b11d680fed6143ad161d642d47593dba1d40b471d602f1d5cf6e87562cb1f71d408f6abe9d9bd9d8e3aa9a9b97c7540dc7532d1da3ae3a906e3a881c7502aface3a411c74b238e9e738f6f584af0e9c0e9430b5e1d341d24162e2e3e70f3ad7b9ecc357938e8e5987af478e8c0b17179f1a777ef18e9c277656,0x7ac03606e5f1d70371d6c8f60f1fdac283bb378e1cdcc1f1cb1d481d48777ad63179caace8eae0ea824698ea20ea203c66e2e7]) (by decide+kernel)
def stopd7_87:=stops 32 [0x8963ef4837d0ccba91bb4038087eea3c2ae928afa1ca9eee574a25091beca6ea112c7de906fa1997523768070dea30233e9065a19e3268017b62d08a78319b5f001073d7c0019775f003f90cb1410ffd]
set_option maxHeartbeats 0 in
theorem stopl7_87:stopL7 stopd7_87:=stopg7 (stoph 186 1872 [0xea03fc56d58184b215b560ba86e6bc3ae0551d078ec20ec00a56d581e32b6ac04a00350dcd7875b085d4745f1d7c35dd32f8ebe07e7b3bc74e5f924a00f477afb95e2f7639bf925a2ffb9bfb3e39611277915631d781d70b8685ddb304d308903c66e3ae83ad970d0b76cc13a97eb7411f4631cbc75e35ba1d74b314e78e5e87,0x6a5fdb57addb51787ea1a80dd57875e082592d6ee6a0f1d941d90175019c6eabc3ae858c0632d8bb9a8bf1ca1d8c0f765f8ed0ec607d3065f37f2b9f1cba61a711cc6c34e3ca872f7d9c7620da760160d6c6f6f17c05802]) (by decide+kernel)
def stopd7_88:=stops 32 [0x69430f95c927f20cfc335f2431bd841cb47f20cfc31438c3e5f1175747cd3e93ca8837a19a9f43558898e85db3835d08961050355a0c89c77037d0d167548e1a940726ea2068f7d01415d523054d81fac0a71410ffd]
set_option maxHeartbeats 0 in
theorem stopl7_88:stopL7 stopd7_88:=stopg7 (stoph 108 1880 [0x4d6d1e3b803b78cf3ba8f52747ea3c76e1db47f7f53fb1f4d3f2f1ab7602e18c76d03dd80b2631db00f774c76b2980ee0ed6631da81718ed20a03694f1cb02bc1d941d84143c580b800b80ed00ec80ec00b4c06b00771de3140e99a3b303b114eddfa7f44aa60c7631d1d7c1d9cc6ec76703f1bff1425907662997bb2f0fb147,0x772077135b7b051]) (by decide+kernel)
def stopd7_89:=stops 32 [0x419f8648abf8062fb0088e9ff523d907370ceaefd3a470d6e0393399067e1997c024707e5eefb7f9d05ee005959bd22eb24e061f73684657b0e54ff70c57c4647fd081569f4265bb9067e19afaa5de11833b909430fb7]
set_option maxHeartbeats 0 in
theorem stopl7_89:stopL7 stopd7_89:=stopg7 (stoph 155 1907 [0xf74e02981eef6110fc9fe02989122887efe56bbd9e4d1493f1403607fbaaed257ecd87b83c04f03dc01f802896c05322268b6c311b7b9a6847d9b24e29b36ed5107903527ac5e97b8f75ea20a88fbe4f60faff5bdfa42dbdb305acf47db2cdd5a87aad6157befc9ede0160f737f59dc22192814f68fb588325021fadb1bb5b7b,0xafc9c226da51f478c4da648cac9e81349254cdcf]) (by decide+kernel)
def stopd7_90:=stops 32 [0xc45890ea204eacfc3353d8d1b5f0d563e7d135f0bb63f6f8304edafbf7422d83cec4856befdd34d7c2258f9f206be1aae2271f08b6831a75d30f66f20e5e1923a7878ab7e018ed688e91200303fcfef]
set_option maxHeartbeats 0 in
theorem stopl7_90:stopL7 stopd7_90:=stopg7 (stoph 232 1917 [0x41e501e4c1e481e441e401e3c1e38512802a078d01b30a98b0f1847826c0b6029cf0f140f1001267bf6049829b3560f660499e366ac3c483c381e8c3c0aa05409a491e2cf6280d600f253429a691e181e281e2437f40630502501e201e1c1e18025001b8019c1406a15f71e144e1e0291ec8d97a63c2846dae4e46e4dda0361e,0xc02d61048f300a3c71ec7ad23d4ca1eb0147ab07aa079714ba8f1e58147a907a80d7a506bd536999af4452281280f1a0f4e0f4c0f4a0f480f460f447a3c680d984327a3c7a1007d07a00550a879f3d81287b1e78f5980d40f3a0f380f360f340f3201280f2c0f300f2e0a6c528740370a75331e5802503628924501a81e341e5,0x1eefd8f6c7acc06c2c6d59bf61e2a7b43ce804983da83da09f5078a3d483ce00499ec7af3d8f660f640a6b527f40358a55012603240f621ad5f1147a807a0079b0799078f3d8f6028140c903cd03d79ee3c1fac2c78f5]) (by decide+kernel)
def stopd7_91:=stops 32 [0x226c7cc0d4004956eee08947ce8c3fdc47c9100fd3e3f0e5406ab1f3e898276c2bd6be11667ee920c68f97d0ed1bc924707d4e0198d3b904f43684ba413d0c15697445d5f1ad427b4fa4f2c7dd866b03f5946662031224fbf]
set_option maxHeartbeats 0 in
theorem stopl7_91:stopL7 stopd7_91:=stopg7 (stoph 191 1515 [0x383e683e603e59e8a03703e503e483e40ee0c567e8f8e3b61f181f141f101c301ab49268d372f8c7c40d1f0cdfc77b138aecd8f861b171cba728b571f08f599cbfbdd87c107c03d677f580583dcdfdf95d83d3ab1efc4e35610451bf63df09c6ac07bd03c7bc07bb06381387fb1ee80f669c0521c3dc83dc1eb317b4f271edc2,0x8200b3833503bb0280d60fb00bc60d7833483ba82fa03683ec18c1a6066807740501b80348a63eb80269eb5fb46d54e6bd4f8e5b34eedd8e5a302a8066d98fac0a1e3ea83ea03e981e03c83e90cc7cf051f200ff63e711ecc7cd0983663e919f1f4476ccc19b67df500c60fa00be83663e783e7008d003]) (by decide+kernel)
def stopd7_92:=stops 32 [0x3f421d8746410fc3558f9f44c13b6be116a7ee863410e7cbecd28de91c0439f5380667477153607eb036d815a10ec7fb119088ff46ec50100c208f842bf46a61e100cca7cba413d0c6ebfe8f1844fe413d0c6e8d98447ddc00d04f9f]
set_option maxHeartbeats 0 in
theorem stopl7_92:stopL7 stopd7_92:=stopg7 (stoph 152 1643 [0x3f51e80dc0fd20fd03301b402501f9c1f98147e52dda3c7e4006d07e307e20df66cdf66f18a3f1068fc22717766c7e105363ef03ee83f003ee0ed87db07df0c9a1f780f1f74e7ebc3ee1e8fb6593da3d38b1f6817d8b1e3ec82f1cbf7eb33c62c782340fb263163c22d2516afaa2956f7ea2956f71cba7afbb472f62878b0360,0x331f5c763de9d0d2b663eb89c6ae3a1a360b39ed98a3f881fec06b07ec07e500d807f007ef0093198a1e3f5806c03f703f5006e8cc7ac1983360690280d40fda7a3f603f58]) (by decide+kernel)
def stopd7_93:=stops 32 [0xfd3a470d6eff301c99dc833f0ccbe012383f2f10347fba084229fc00b2b379057e2a6a0cabe903f5abdfe602833b844b0833f0c1b6abe419f8608cbe0036c314f8fa419f8612365f44557e00a6d57c2258419f8608cbe0048c2b4ffd]
set_option maxHeartbeats 0 in
theorem stopl7_93:stopL7 stopd7_93:=stopg7 (stoph 133 2034 [0x278643f72d34e93aaed2561b786fd9270f7078fc3c5b668b676d1c3c06800aa19815407b6756fb53acd41e3f16d90d41929621a8bc223108ef15e2be863bcd78b0a2f2fd68a3e70eb101e4289579440aa02212d80c88710d202f53d7c7346b39797b1e0c891cd1ace617acbf66ab7a11d9eade8c768ab7a5e5f9510b0fadd672,0x2c8ff2b5d1c43d224dd19b453c5178642]) (by decide+kernel)
def stopd7_94:=stops 32 [0x1215afbf74d35f08963e7c82af86ab889c7c22da0c69d74c3d9bc83978648d9e0141e26de34ae6048dd6103fd200cd6ade419f8648d7c3c53f80c0dec5957f12b47fbd49ff22a603458e0eaee41adc00670113d7]
set_option maxHeartbeats 0 in
theorem stopl7_94:stopL7 stopd7_94:=stopg7 (stoph 143 2051 [0xd601e402a802a801e40f17528a4424700793d60f0f2a28d9af6280f200f2100d615146cd24409305c80c67a033803502964067006e00630094055638477f0fb40aa1221f2e4910fb56211563f4e4b1347ed135e26cbfd11561cd96d7f82470234e63eb47e68fc39b03bd0ac4f519d49cd8f747f37c6f82212b6fe3f0f02a820f,0x55040318cc21b0b39019cc8a0370031911ce5980ce0a59c84c858829a019105189c40a73]) (by decide+kernel)
def stopd7_95:=stops 32 [0x361230ad6fb4729fc30c2b58e8ba5bb84db7b0db0ad6fa22eafbfe8d6afe4f69f5f7619ac4896188b121d4409d59fbfd866a188a7f1a36be1aac7cfa26befdb0bb6befdbe0d7dfba11660c1079cfdf]
set_option maxHeartbeats 0 in
theorem stopl7_95:stopL7 stopd7_95:=stopg7 (stoph 161 2080 [0xf7603c845f636acd86c20780d04797ad1c80682cec06c0536901e4c87ec4d24501e402a802a848bc72280d6644a24ca4da52242b40079019208502a8288322118483246419108520644163c24700aa33713e2893a9b07be0a05505eb00bc0a1ef9924905acc8aa80ce194e72cc06a2de49a413e3c0c884cc07e085202a8019c,0x1004678d23e947cfa4ed9c7b5bd43552c51fd676fdb25d4975472d72cc2a13d6d43393dd43523d6561b086c06800790bd6c80d049f5e2af]) (by decide+kernel)
def stopd7_96:=stops 32 [0x104fc3081a5f209f862be0282a3e67209f8612b4be413f0da92fbfde040ff4a4140d142cd47074fe91c33f7fbe4947e9fd23054d9f86687eb7ba3d447747094a3b089fdb06d862b7d2d15bd1153f29b08df]
set_option maxHeartbeats 0 in
theorem stopl7_96:stopL7 stopd7_96:=stopg7 (stoph 75 2118 [0x3a2ba28b6cd94da6ae5369a72130212c0ef46764f6dead1d3fa1a78f636d6dfd5ab1fe387f93d397db5eac06800680bc403199fd4424042511cfba18f87f2f7550d20b6a909217f2751d3f6c24d23b32]) (by decide+kernel)
def stopd7_97:=stops 32 [0xa0ab01a4b3b9066e18345abb64533000d12cb3e7727d2bc8068a7e8a60fe192383bd078b834ae6048e07fb270f1637486aee4eaaee199c83370cd5df4e919b917b11f4d9d2725a700e08bcf99c827e18afa4e4a5e415b800d40fd7]
set_option maxHeartbeats 0 in
theorem stopl7_97:stopL7 stopd7_97:=stopg7 (stoph 125 2125 [0xc76c6ae1fb16a602994121fb16b4bd3a2974d3a38e3efdd492e9a9491a70c1d349fe1128abc66903a69c7592e92797a6e9a9454926952728e3c60e9a4d9a9471b7c70c1d549feeabc62eaeff0f377f9b08abc7dfe407101841caea26aa43cd3a4e40c2073d22f4563d3b01c4569d51ac66c3f0095e3366c3edcb8e9cb9bb628b,0xc603622eda636]) (by decide+kernel)
def stopd7_98:=stops 32 [0x32271d13b67000c37047bae921b82c6eaafecfc6dd7f6437875d44c7f82df34116cbafdbf8b7dfb61bc2af86680487c3620abc3c46959bd22acb33e00f14ef7a0180504fd9c3352203c49e0020cfde000d80fdf]
set_option maxHeartbeats 0 in
theorem stopl7_98:stopL7 stopd7_98:=stopg7 (stoph 272 1923 [0x5d085c25a7df83220f8c47856c10b6532168160d990b203220f8c47856c534ea99e306448fb0b8c85807e407c5085708562990aa0b06ce18534026c7ac40703f203e283c614d3ba172cdcba7950f1900e15a1e6d32150b48063c6ca6e190a41b6f83e5343ed576a7c70dd6abf1b6cbb3743289bf4d13b960d9cbd3349900a133,0x821a821b4a6436042f0435810b840a83f483e503c9843514d36a21a42178c640903c88280dc6321a0219c1fa01f24219821802194a643204318431042f0cc8610198081307900501b820501fa01f241e482180a69bd10be10bc4320441f941f201e3c4e2a501702170216417670c810078e15c0d202b625901e0f1a5bf405908,0x83cb14d32a018c02501488108800190fe4bc602b040c840c03cc03cb899d10fc01a410f85314874086a0860087d087c134a016421dc21cc21c421a4218c217ca643d8409843d03c882e321e4060618280dc10e010c453c643c040b83ca843b8290ec5321d4878c816079408740873006e2990e410e210e06321bc1fa41f2821b,0xb811610340f320b4d31a01709603383f503e6]) (by decide+kernel)
def stopd7_99:=stops 32 [0x81d8762d745d4030112ae04147c6bd418bed3740222bd3e0fbe0008971e88381aad0044e3a73a6ba722e1a2ba6961b838e116eba586a0c38ecbe8879d433962248051f7c00112e3b100ce3a346cba18355a7ce804468fdd]
set_option maxHeartbeats 0 in
theorem stopl7_99:stopL7 stopd7_99:=stopg7 (stoph 237 1621 [0x3cf8290b172e40f83cf02fa2c8802980ee4320281e201406e00af00770077087f31cb0603b840483c38280dc00b86320781e742221c1407721903a0f380a4057803b804584430442840e040403f603e783cd83c304420441828d5e100de00b810fa10f210f010ea4a43904358434043090c5c81b07eb07ce079a08822520170,0xc05c080b078905f407731815e10540f520a6c08b005c005c00af082907a805a6403b96c0c3082407a3088a088908883dc641403d394d506509641383d30291147a0d99b904c0f4a10460f460be911203666e41203d11e8a41283d20444042e80c891e0d980fc13f41b3378603e962641103d08cc85d2190420f400a403b8410,0x1df9118105e478a402c82f1905c478be80ac014e4b905a0f5a0b2cbbf2204c62c880088b0505fc17190fe33c771d10580f560be80ac77f0c82b07aa0520164160fa8a1f48f74c807905174c0af080c078a05f408b31e396]) (by decide+kernel)
def stopd7_100:=stops 32 [0xb1b557ecfc5bafd90de1aea247f81be6822d2e8b1aaefb7f15f7dbf083e6af8d6a13da5d27951067c3352f99da80225b2ebb0bcb8382d2273e1f2b7c0272aab844b080661f3e894004ec2ecfdf]
set_option maxHeartbeats 0 in
theorem stopl7_100:stopL7 stopd7_100:=stopg7 (stoph 165 2098 [0x84050ae7d63c72e41c040d0bef7fec88f1d1a2218a6448844800c910c5910a53f641b84153a54cc884081920501ac064820ea5c88f2980d60a41b04153a542d991060306489797e34991074e950b66441028b57021005fcf6042044702807a632289075edd2a31e8f7a57015022342230165e32f62d983224783cf80bc0b0ad8,0x1142114053227c9644e94c897089e089d089c089708961980da1138532258226c2264a644b844d0036844c044c844c14c8960897089625224c22486644a815b14c894299126630ad85722480ad8c71eaf4d9d3678e58b57a61f8e5810807e367ed5e36641c]) (by decide+kernel)
def stopd7_101:=stops 32 [0x1c02ed2fbce035ea79c0317d9f2ea22bd43f48695c3558898e85db3835d39161a2b4d2c360e3845b5d34553cb0c830e3a5f448ff01e74be6728892190f8d1a5d0c1aac79d7ae8644c744ed0182ed8eb81dd0c6890cfd5]
set_option maxHeartbeats 0 in
theorem stopl7_101:stopL7 stopd7_101:=stopg7 (stoph 99 2210 [0x32cc5a78c56603682d5c58a0368ce9810853a611a603b84cfa22b3588a0368ffe9844234cf242244d5e99d4b3a603b8cc06d29d3940772e34c077007732d3d3655175511591e8ca41245251255252846634e980da13301b4214b38c58a6a84a2ca45a34e6351d8f4599645cd3]) (by decide+kernel)
def stopd7_102:=stops 32 [0x44d00c11747c6b48813da3d27137c0162a7d33b444b4ba382a44cf87ca526a525a5249064e540d1a5f0c1aac79f7af8644c7c4ecafd23b29142ed8fba2070bb63a3b10bb65de0cdac742eac0d53700c88f9f]
set_option maxHeartbeats 0 in
theorem stopl7_102:stopL7 stopd7_102:=stopg7 (stoph 121 2213 [0x2c40210f645f14c08408bd08be08bd08be29b322c0f74d9915e53274e981080aae04200bf9ec8bd01fb9fa88bc08bb08ba05a645c845c045b8ce5fb22cc22b822d8155c5856c478108031403d31810863155c8b908b405ab9170331645a02d322dcc62ab8a2c8ac31916a63964558cc8b505c64550cd99116c0a04200bf82b32,0xc914f524f0a77ee37ff283978f5a7dd30f162eafb121c3e9d322f82]) (by decide+kernel)
def stopd7_103:=stops 32 [0x48d41f31ad4fa22eaea46a0f993da3ea263e8a260022e5727cba916877e9fbc0cd27163ef0334d1d8f0334b159ed2895e4113d019a6228fd134821f0cd27547e8d25b90a4f4fda27157cd1c8334b151f4efd9b938b1f34761629bd004113cfbf]
set_option maxHeartbeats 0 in
theorem stopl7_103:stopL7 stopd7_103:=stopg7 (stoph 101 1975 [0x7ff2eb2832410860f845301ac230021081f0477ecb918010820f8000dc117e0aae50998c72e5c26603f1b3c72c2c731ab76ccdcacf19b95dcb4fcb2cdca6f1d3099897578d9858e6356ed9b3578ed8c1922990800f7c4b0fc7df858e5320fc1ef0f7180c03befc5907c0f764a1f6f2ecede1b99441e84efd]) (by decide+kernel)
def stopd7_104:=stops 32 [0x99ee169f5e6014167749c99b8dbaa4ee2069402dd37a448b47edfb7f9d012b6237aa409585ba777fbc0bf881a3fdd05fc3953fdc6fea0ab4fa48ee53f9609777f9d054ad416e9dd123e8a28572aea46a0f99be22e35add]
set_option maxHeartbeats 0 in
theorem stopl7_104:stopL7 stopd7_104:=stopg7 (stoph 75 2241 [0x14be354db4d17bfed1ff19a11d53dc2db70b6d59ba80a20a6eae9a2db35593234d9736d34534535d5729b4cd17a78f514d74534d7559335d84652975965]) (by decide+kernel)
def stopd7_105:=stops 32 [0x3370243e3f5571cf4df4b64fc5f5831ecdf0245720ff47ee1e45e9bcc1503953f6ef37f952ca7d48f47d46f49c9578e7917a6f7fb3b74fe3e29391f2fa570fe9392af6045e9bc3457f7fbe4bf872a7fba825f246a69ff42055afb4aa5fd0a534be62ae1afd]
set_option maxHeartbeats 0 in
theorem stopl7_105:stopL7 stopd7_105:=stopg7 (stoph 47 2243 [0x70a27b610e14562f7fabbfe50e14ea9ec9c60058e8455f74cb2e3a641f7f87db56edfeaeff0f75556ebaffc5b76c58b2]) (by decide+kernel)
def stopd7_106:=stops 24 [0x298c5f55917d43614155b6eef08343959fba5436be282bdc8369854db0388afd6c41a692ddc82d3fa5fc097db0a08beb777fb3c12fe31f80504fbbd2e8ded8454344b2cfbf]
set_option maxHeartbeats 0 in
theorem stopl7_106:stopL7 stopd7_106:=stopg7 (stoph 57 2245 [0x4a6865f5346256c6f46946d97676772e5ed2d9da0c43b25d9dcb2cfe01e9695d86bc3b997295adb71cb2f69b69a6cb9b6dad]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++(stopd7_1++stopd7_2))++(stopd7_3++(stopd7_4++stopd7_5)))++((stopd7_6++(stopd7_7++stopd7_8))++((stopd7_9++stopd7_10)++(stopd7_11++stopd7_12))))++(((stopd7_13++(stopd7_14++stopd7_15))++(stopd7_16++(stopd7_17++stopd7_18)))++((stopd7_19++(stopd7_20++stopd7_21))++((stopd7_22++stopd7_23)++(stopd7_24++stopd7_25)))))++((((stopd7_26++(stopd7_27++stopd7_28))++(stopd7_29++(stopd7_30++stopd7_31)))++((stopd7_32++(stopd7_33++stopd7_34))++((stopd7_35++stopd7_36)++(stopd7_37++stopd7_38))))++(((stopd7_39++(stopd7_40++stopd7_41))++((stopd7_42++stopd7_43)++(stopd7_44++stopd7_45)))++((stopd7_46++(stopd7_47++stopd7_48))++((stopd7_49++stopd7_50)++(stopd7_51++stopd7_52))))))++(((((stopd7_53++(stopd7_54++stopd7_55))++(stopd7_56++(stopd7_57++stopd7_58)))++((stopd7_59++(stopd7_60++stopd7_61))++((stopd7_62++stopd7_63)++(stopd7_64++stopd7_65))))++(((stopd7_66++(stopd7_67++stopd7_68))++((stopd7_69++stopd7_70)++(stopd7_71++stopd7_72)))++((stopd7_73++(stopd7_74++stopd7_75))++((stopd7_76++stopd7_77)++(stopd7_78++stopd7_79)))))++((((stopd7_80++(stopd7_81++stopd7_82))++(stopd7_83++(stopd7_84++stopd7_85)))++((stopd7_86++(stopd7_87++stopd7_88))++((stopd7_89++stopd7_90)++(stopd7_91++stopd7_92))))++(((stopd7_93++(stopd7_94++stopd7_95))++((stopd7_96++stopd7_97)++(stopd7_98++stopd7_99)))++((stopd7_100++(stopd7_101++stopd7_102))++((stopd7_103++stopd7_104)++(stopd7_105++stopd7_106)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA stopl7_3 (LA stopl7_4 stopl7_5))) (LA (LA stopl7_6 (LA stopl7_7 stopl7_8)) (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 stopl7_12)))) (LA (LA (LA stopl7_13 (LA stopl7_14 stopl7_15)) (LA stopl7_16 (LA stopl7_17 stopl7_18))) (LA (LA stopl7_19 (LA stopl7_20 stopl7_21)) (LA (LA stopl7_22 stopl7_23) (LA stopl7_24 stopl7_25))))) (LA (LA (LA (LA stopl7_26 (LA stopl7_27 stopl7_28)) (LA stopl7_29 (LA stopl7_30 stopl7_31))) (LA (LA stopl7_32 (LA stopl7_33 stopl7_34)) (LA (LA stopl7_35 stopl7_36) (LA stopl7_37 stopl7_38)))) (LA (LA (LA stopl7_39 (LA stopl7_40 stopl7_41)) (LA (LA stopl7_42 stopl7_43) (LA stopl7_44 stopl7_45))) (LA (LA stopl7_46 (LA stopl7_47 stopl7_48)) (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 stopl7_52)))))) (LA (LA (LA (LA (LA stopl7_53 (LA stopl7_54 stopl7_55)) (LA stopl7_56 (LA stopl7_57 stopl7_58))) (LA (LA stopl7_59 (LA stopl7_60 stopl7_61)) (LA (LA stopl7_62 stopl7_63) (LA stopl7_64 stopl7_65)))) (LA (LA (LA stopl7_66 (LA stopl7_67 stopl7_68)) (LA (LA stopl7_69 stopl7_70) (LA stopl7_71 stopl7_72))) (LA (LA stopl7_73 (LA stopl7_74 stopl7_75)) (LA (LA stopl7_76 stopl7_77) (LA stopl7_78 stopl7_79))))) (LA (LA (LA (LA stopl7_80 (LA stopl7_81 stopl7_82)) (LA stopl7_83 (LA stopl7_84 stopl7_85))) (LA (LA stopl7_86 (LA stopl7_87 stopl7_88)) (LA (LA stopl7_89 stopl7_90) (LA stopl7_91 stopl7_92)))) (LA (LA (LA stopl7_93 (LA stopl7_94 stopl7_95)) (LA (LA stopl7_96 stopl7_97) (LA stopl7_98 stopl7_99))) (LA (LA stopl7_100 (LA stopl7_101 stopl7_102)) (LA (LA stopl7_103 stopl7_104) (LA stopl7_105 stopl7_106)))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 32 [0xa20223f468a36225378a6d02845ee097fa6b0fddc4c7f00bb964102a287661fc0446ee47e85ee2a283b38894d2299c1458fea9002ee59040aba0a2cbf8088ddc8fd0bdc55d29943f8088a0ffd]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 178 1092 [0xb757c72b50746b189391495c6d60d8ce0f3f3a147ee7ae7d1b826f704a1e6d27ec93ba4f590b8bb24424e947235b464ef3a126eafb49fbaf4e44fcae62745d3d8862148f83ed239f783e8f685dd5f1ed133b7baf37a3ca36bb7baf335833a54aae2f3a53bda7d79ce95609ac685183b6b9f5731653ab9272b58360855c5e3f39,0x1c48249e8cb3f0c1b34763434257]) (by decide+kernel)
def stopd8_1:=stops 32 [0x14e214a2238a83a58c0f56126050b1530008887c70422da3f8028dded44451f00209963c04718e8932731837f54c7fb8004cfe919e8009f67d70cf405c61830018887c1097d]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 233 1122 [0xbad8398e1775955cc49ee92718cbedaa499a53fc48fc518e9c824ba2692ab7ecd26f9db127a8b3f18dcf2989149badbcf2664f1cf25fe4c4cfdf7935db127955c862bff898adf3268e7c3375f723272b1633753276f84b3cf39866f646ea624f2aba72e6412b4bac5cbef22e157174f9b788997f98fc807a67231327ca3ce721,0x3127a0929c98f6466b3bd6311f4da0976c401f89caa4cced412eafc2255351d5d28e9d2242f3c9a462d177944497fcddf1ddd48c0ddd73d397885c59189dfcc93b]) (by decide+kernel)
def stopd8_2:=stops 32 [0x17a814a8162bf875a0df8f704597fbc046025cfbed3b8a7514e61422233786a888ce21fc0044b1e0020cfde000cd7dd046126fe294007443efae0026c14ec28b88a0045a80b388ff]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 312 1191 [0x65e3ce73414dbb635d1229269e292892a9e7e076e89eff22eaf90ef92551b8f3c29358f253c24c34c54f14cd4c71701f8573694f3b894f5ef1b444d318e59ce403d3bfe794e612d52ed2f5203f0451cc32fcc9849b407e05f3b69b7b917c694e608d3558122e2cafa6c270a71a4d61757e66ba928df4bb61757cfbb892e66b27,0x579eb36a152a01e86da9fb28429e5257eed97f2d2e9ace4f9ebd26fb3d8279d95edd3964974cffc936b8995df7eb178a7989a8dc6ea4c24ca79a6d2bbbc916aecfbf68c463e6a723b1be9349369e89b2b8b649ac98fed3fd1ec4fd262ca7cc79394c94bc6e25529f726c137a2e2ca3ca625425ba4dcda35122694eedadf2dad6,0x3deccd03f13c4c5ef65e81fac188aa0f2ad9ea2758c6859dae6a9b56de93f7da3eefa9b15d5bde6c9e4d1f7728aa1ec4f26947e7ee4de6f7bb8b]) (by decide+kernel)
def stopd8_3:=stops 32 [0x39c2df83631fc2f56f0eb41bf2c8a47f980dd4fa1d6837e811e8c253d818588d8bf85ea052ade1d64206fd3fbc10602d4f9f43ad06fdd27f7f794611c5c02f50295323b184a790388493f800460ff7]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 268 1145 [0xaf6c3e2fcef871f77e6ac337bbf59d741feffca8755de1edee26f1e89be3bd84e104e00226f961378d7e86c18fbb83f6a26e91f0bb87b6aacd68fbb89b61b613700e03c026e1e136ccfaa177822690a892437959e02d8de573f2afad05d8336fad1b5f84d7158e2440fad6b4fe84daad5613681364544d60d35956a092ab5ea7,0xc4d10389d279c1cdb62741cc368e1e389a073089d47ae89d23ad0e3fa9c4e803899c6aee3faeee1cd6d6d8f8a2730ed84e703a354c273961398cffa135826c4e504e404a41caa5fab0ed6fcab969a81e83e289ca7a3eee0ddd63f03d3bdde8c684e404d704e31dedaa1fce8c683ed0d030ed0d1ad6d50f89c478c0c38aef54de,0x9dc09da75d4e861375d5aed6eefe7ae8c2760cc4eb1eba0ebb5b93e61135027afd1]) (by decide+kernel)
def stopd8_4:=stops 32 [0x1063a773812fe01bb886fe09bbc850df446d04dc31d081042aea53e85c50a0bfbc00419fbc0018c1f5f700082a1d0450018bfde003038f9f582000bd5bda2bb0bd4fd32c7f0014ab7ae080e777]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 238 1263 [0xd1286b3eb55bac439b9fad591b7a50517c8f5f1f154a7ab1dfa5397c8f40f3eeb28e521d67c4125fec77884d620967c83fba202f9ec72ce1d3eb378bf7335bbbabccc6fb70ebcc1f45e56e3cedec41cdea7218db92348c6dd168de97ccab529d178e250a6d952bdabaef3b267715593c9348f25dc3d1389e40cb1c562032cb72,0xae98acd8c5f37d4da5aac2eae62ceae47123895a18c73bb9ce4af9cb9d8dec6e1c9d33bceabe338825dcf5db5fbb97193b49bd5308f8aa56331778f23e93d54d5c9fac6075831f164b46a34c5ec7d282bd8a35bfb146b77706ab44eb0c7fd8ad7]) (by decide+kernel)
def stopd8_5:=stops 32 [0x4abebfd4287ee5d23f800c35dea0c1838164408211d2fe0880030dbb98390437f04a1bb88da09b861a1020816b431b150229fc33c83811fd52005dcb2204108e8ff0c728f7]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 213 1306 [0xb66678dbdc5e373cf9155de29ade7dc8dedce7392fe73d898bab9246dcc4ef3b2b8377e74893492c7c62893bf3ea590f9ed9c89bf8dc396aef6b6fd6226198f9c5745133b17cdcc1f146e7a306d9f5b16cb52abecb4e862fb2d16bcedf64ab0be7071c626db5d652f9beb6cfad9badf2854335b9e777db28eb28558dcb39cc56,0x669aca93718de6f758deeb166de2e1da4f3f12779db93d644dd9f43b49830ac7a24fd9c82420f31dd77ad2f8a4ed8b3e]) (by decide+kernel)
def stopd8_6:=stops 32 [0x840448e951e2a340e98fe216f2889901108de640e9a7f10dbc12ff11b90a0f9f532022015fc82c7e33a5f43f15162a245438fe59042de51132024cc5fc436f04bfc4de4283e7d55f4cff]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 197 1352 [0xf6fdc93cd2f9b83236c6ceae41a271ac50f3aa68fe81f334a7e46e138988e2f924bd360f9fc462cfaab96717ee43109c49872d46213893d4d6202bd9379bf5fb26ff5ad011c96ce7044639fd41579c2e297cdc5f9ceeb4157b3ae4fb93b9f5af97cdf9fb5ce1b59c4142fdcec6096b9e1facfcfce9bbb3f33738b2ce69ac1c8d,0x8636853eef3bae79905d9ba9ad4fdaeb6f529c60ac6dea51ad86516726e3158e7f3b07a879c]) (by decide+kernel)
def stopd8_7:=stops 32 [0x1660828cb4860c00999d90082658f011c63624c9cc60dfd531fee01859821bfcc604ba85fad81586076a7f60c0121be870aba212a13ea44fc020840449280048eff]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 356 1384 [0x534826dec64f2aba0945cc82562e68051437a9071eca4d3feb30ddfccc6ac4bbec275f7b8b590659d5e59b6ce59e641cdb641967f7ea6db393cf9f48924499ff85a23465fe738ccb1cfbce7d6581284d0c4918b57367cc48c587ce8cf253275df4eb002c57eadd7c72e45138e34e1218db3feb8c25996197572488562ef3ccd6,0x6890ab12d56f3c2cfa4a0354a8879999d7cdf14c49a51a53a5526df44f30ea684b2d144e8900a235a80d508c4cfd4ed521ef1206a8462666ec4f84d88dab69e557e64113092693493c93214dbd89b1217531307983f7375d89b11adcd14ad8682562c66ebafd1073900f4c65ccb21d5ab30edf2241264e9121ead3aa566d9cb,0x4a18c798339293f326392b4418606a8318f4d2e92b4ef94e3ae606a9930324ff127459c6260a1152ab967866b040d5398c770a41e80d532cd546667393ece6dad8423cc1c7e69b01aa214ec722752812892ae7bc4ab869e928de892]) (by decide+kernel)
def stopd8_8:=stops 32 [0x24c18dfc52800e507df5c004d82bd8702a14002b50166a12a44292153002067a471746cb181eac24c0a162a6006fe13ac0b550bf5b080956fe1c68fef293f8028a0ff7]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 360 1309 [0xd282e382e102df82de0efe62dd068ac23ba8b8e794985601dd45c60dcdceea6035408b8a785c405c581aa0b860b8405de61704e6e7750fad942e002df86ce2f1bbc1fb3baef16f816f416f0861fd6ddf9c5bb05ba0d17503f6aee7745d4efce2dc8116e0b185b70229b82db029c1ef6955c2616d4e77155b8b680b66127ba6b7,0xe702b90d11734e66b5ba09035416c816204e29f11eceea2e619c5c5ca038c50b172ccee77517081aa0b92631406a82e502e486668cd14ec30a785b3db08736708b8c0b860b620b0c7abf15b80f159caaa8db5b5fb306103541694e6ccced85c805a505c005bd05bb0d158cd5d1720871c5621dd40d505af05c51de2e2cc2c382,0x327174c1748e62a086b4301f41730a54585550be2c5c105b4058f058a0c101f430ba80bba0ae86736285dc05db218bb40bb200fa0bb00bae007a77f2da03e82f98a560bac0baa6716cc163835807d05d405d105d305d2005f05d105d005730d9a35b39b142e2cd9c52b263636685d5f9985cd33bb6175724916800e2c682e782,0xb8b17b017ac035417a808b180b860b480bce0bc20bbc185d505a01db045e933e2f402f382c914126e69f3871508b7a2f302f28ff50bc80bc64b17881784ce61644169eddfea17501744ce2e782e71cfd6888bc02b8b8bbe0bbc071640]) (by decide+kernel)
def stopd8_9:=stops 32 [0xb7821d743d90b9a3fb0400778ea824fe01772c8208652a641eb8fe01772c8204c51814254b8a950e4a12a4c282846810d4a1148c3f8008963c00419fbc0019afba08600a021cfff]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 262 1283 [0xb40bb20a8c5a5762bc02d5d9f7f28be00bdc0bd40bd00b2c0bc80bc60aee0bb00bae0a8a595c58b960b840b580b165c151d387981aa0b480bea185f4198ade2715a8b82bc9e2a20296028f028b09e3d85f3050b05f205f12e0a17c017b41690164c1788177c08bac0a160a865822f799f17b817b4ce1ddb0b8b035416a817242,0x7ebc5f83d6e4fdd7f327afd58d5bd7d6342fb8cedeebc3eac6b5da7cab5bd337b4facf9560c7b1b6d1d8dae7e53ce83f2808e4b48501aa0b5a0b38185f617eed9d9c59b1d359d7f501aa731730171437c28f99c5c4398b32595c5f205ec022cc16e2ee02ed93f8a8e5857a2577dfab8be20bde0bd60bd20b2e0bcc0bca0af20b,0x1824c3a86081c0fd8c0e1a9c6041d8750c0c0c0a0c0823180c758dcfd78c045b2faf6eaf4e6cbeb5dace37836e6f6118049e2bc8fc3009ae7c60005ff2dc9fb17f84eea7ec4c5fd022fe0e8bf67a2fd08c5f92cee]) (by decide+kernel)
def stopd8_10:=stops 32 [0x34241623228fe81822a0419f3ed0908b9e3fbc00419fbc0019afbc0011bfbc003a41f7d70006ba2914858810e2a838848bf8090bdc128fa7f608010b208404afb42a3f53e953a41c3536df]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 315 1546 [0xfa9eeba754408c0f24ea7db2bef77402a971021454fa6c01f96409f57e8d557b1a0184c880f4144f9bf2c9573fdbb06a9b580e4009a1bd880ca47a9f4aa7f55f82aff37d18f01a42a93095585af538551660966dcc9f31106acc4d6f51cf947e69dbe49ea301c8188212189950fe7c3906a97bf3eecb5e73a474f3f4ddfa679f,0x9426deabab1ebf7f22901784ff7bb7ac99ca8e49ca3cbd8e71afdffa202f1118e713e4a9b04b1a57e8de6016806af3379039a6b229378bf6bb72ce28a59073632b681cd00600dfc736a5898ca7caa24dbd03d0f6a83b7af27607a1712066af28dbd4f6e07a053d6b38db901e814b24e6b7af03d0888335b99b03d03114956f75,0x3deeb36eead7c5c5e66d4dabbedafc21d1c49204796cce9658d134f9f55e49f778d629e2258d134f9d5b1af276813e554a6de96340bf8026059254d5f1a463e9bc4b1a05fc0130c896491f4f]) (by decide+kernel)
def stopd8_11:=stops 32 [0x55183040032286fa040683423228aa1437da88093448991182000b14702c5c6d1a71920b168d4702c464d1a29d468948c859102084744162990326853b510162406ff]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 224 1580 [0x1c9ebf6dd6aebb45fde1ca3ef6e391ee285c528fbba47cef6f4a872776d56378bca947f5bbaa1e7f17043cf1b16de31bd5d043c36bf7a08786c5f822a80543a08786d7e8b90c7cabbfbed20878e6043c5558caa3faddd5676fc9685f9c0150a877725a36b543ee2e62f522a7756c4e3eeea8c7c1f59bc5174c5e9132043c20f9,0x26e31bd224bf0d24fa5936bf73529dde54d6f51d8c5e46a843908f8a27dd62fcfca871717ccc592e98a24bcacb3f8b20e5eda2c394c55aa2f483e75e4d9306ae579cad8b2]) (by decide+kernel)
def stopd8_12:=stops 32 [0x598818214b9d543e1598fa913f008810422640458e8408215852aac34982640440684c20d0e84c3517f5111fd548aa7154a3f84990d0a45bce54132025fc725621a13cfd]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 169 1613 [0x577844e2a8b235d38ebe724edd62e5ca3feab3fab8e7f86abb010c57d0fafc4ee3277c108fb59317e37ccdef0e5ccde4f3a44d9588d271a6c993ac118fa0f10eb1b2e83c4050a63e6f204ba63c9f3b1198a24a3493d76ff7337eb262fc68ffb99bed9ff58b094b68bb422318e6b78824ec6c9f3f6a6c983f732093b2bed4daf5,0xb28ac63d8d772291c55b6ce87c8]) (by decide+kernel)
def stopd8_13:=stops 32 [0x84a853e8aaf1fe21d36f7f795512ab405933021d3b54468b75320e2124fe01bb9663a3fe0aa263eeee022fd47f40c11599f5831fda01881821899808f3212fad15d32da8fd]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 170 1635 [0x3892f07f7b070c74fb87f5defbfa3fa3174d8766287313a0d9f30e2999a44a34f95b64a87f793f3952791b1b7754622a44f95b6ccde4a97759b26ce38a62f6d9397cd50e4f2268c7d218faee7f49aa1f39ea202184fcafa6c9ab617d6f155a2a94aae2c9d268e55c5c83bb4cdf7895257d62572ad8b5e762b7d72efd22d11659,0x1b388ae57d17379d98955c59]) (by decide+kernel)
def stopd8_14:=stops 32 [0x81a50a884521fc0044b1e0020cfde000cd7de0008c74317f801d50fbeb8009ad14aa234a87f2cdbc49d8696819ffa2fe39ac225a8df6ac50239508bb5021627f40dbc2754202d6a1f7d29f7f]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 230 1659 [0x6038d045bfb7108d0a27c98d080d0658682322ec7b7bec7b1bc6526d233e81ddc5bbf0d003a1c5c5011cf0cfe3b3f8b61a04f6d8a1fdacde75dc7f5c5e7e33a1c5f58a1c0c61d0318371f7716e818c2a1c5c0c605bbee76339df4c1fcec7c680067f0d8a1c5f6c33f0ec7c50e1f14bce8b54caf8d81847a2e06102fd673a6f5d,0x33b4870b294e9882a749757a57ef12f521749889b58d1647e9fb6b04be4d31a281a20972da9ff55c5b14bf4b3964c689068729ab93f45bbb14494e3fa7f99253c04c14b37468d080a1a308e345834503f8d120d0c4c4684239787f5de71f779ff83092ce507f78f8d103b8d0e470f511a0cf7017cf45d5c68]) (by decide+kernel)
def stopd8_15:=stops 32 [0x3fb8042c8810423a4ab90bf4ab70d1c185fa182003594ab51fc37d3f68af950a196afeff617e991d97f20f3f571c4fe1be9fb457ca850cb57f7fb0bf3fc11aca7b5c12e9f70544ab37f]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 257 1603 [0x4d1636da8d3c3ffb1b637d469b2c11a745634e1d457b99ac6e71a6c0dbea295d634d1a80c20d322b1a60eaeadd8d1a4ccfb7d5d00b66a34c80c19d3de6b033a6a6fbc19d06922c34c1607ef1a5c375d068d60338f7ea68d2c0d2a0d22580ce2c6346940d6d4db0d2603d6c6eb6b0469206912dacb94690068f022347011884a5,0x8661a8ccfcc23560355835500cddda8652f9bbbf3d83fbed58c3548354035380f3ea1fdf69deef67d4235386986a62c0f9fbd7f38d4a67f7bd3a011c1a9067e9d2bd8de2f9bd7c6a33dafa7528d44675f8d424aae9c6a02cef591dbc8c1d300430d6373752fd81d3069d2c021834f90f534d62f9ba9b9812d0043018d3879d43,0x6b706b615c6b52c35a0355835400c996e35983590358961ac01a88955c6af33986ae1deb0d5467346ad2cef]) (by decide+kernel)
def stopd8_16:=stops 32 [0x542400cb537844187fae1c9f437d3f68595fabd1fe91eeb83753e86fa7ed12faa6006ee59b7893ae407cfda527409fc37cbf10d15f68b6cbfaa6003ee217203e6f0df4fda25f10b9d1f6fabb1fe52e4eec0ff0bf54f7]
set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 258 1705 [0x61fd6d82a40d8257c3e36683660365836500ec61b181b104f8d820d7e0d920d9003d6d81ec4a4bbc6c3357787c6be1dfc7d2a3638363011546c506c406c31c3154236105fcf8d821bab9c6c03dcdce61aecb57c6bf3dcdce61ae8b57c5b86c033e35f9e1af8e65108d7a0d781bcb48d7667c6ba0e21b5be71ae41ae01ab02b7,0xb08065fb79ebe0d08ef1b08b7686ce00472da8db2008e0daa0da617c6d106c1019bdbd7382204b4dbf436800238ef1b041b601b5c37b6b5f1b581b5424faa36a03698e24f8d9e6ae1b48cf8da27320c948d7a67cf8da0046ce0dc1ca9ff6b9c0472daa1b3cd6be023836706f297f51b08af87c1522c61b1c1b1405481b081b00,0x16b6fe37285e37200a01e4fd46af13d81400bc6e306e223d8237085f09b41b8037f4ffdf5b17cdfdf58dbe1bc6de2da8da41b1c6dd2cef1b6c1b443638b1b70b3bc6da06dd06dc1c561b6c1b6806841b581b50011c371b481]) (by decide+kernel)
def stopd8_17:=stops 32 [0xef47eb0d0e952b0510952afd1a8503dd056c9a34fabeba617447f0df4fda1bec0a8537881a503fd7108a7d0df4dda2a45720cdc32e6ae1be9bb455e11023062f70039ba904fc32e4be1be5f8068df]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 310 1758 [0x5241400bc6f10cbd237a96f71bd001b01bcc09b41bc89f8de25b556901b01bc430de00dde04da5805f022515c6ee06ed05ebb73b70894b6ab136e3761e80a80dd26b1ba8c769404c06eb0de0430ae37594c0ac06ea0d6e0560372837096d41db815818ac3748eedc6e802a8008621980812dc6e406e0351b9c1b9806560204b7,0x257f6c7093c26626120c0b202142dc0b2070813f51329063838383013016e382037e037d0a138ec9f1c141bec1be4529b0e0a186fa06f82c37a17134902b01bb8b71c1030e060e040e020df20e000dfe0dee586f33226d237f037e8376804096e37e037d837d037c805e037b03790e5e9b702f0b471be02f1bdc1bd84f1bc4d5,0xdfc0dce632c91c641c4037cf2530fddaf49c4a8718007f31bc471707160182ee0e20580703dda01fc1c541c501c4c1c482a9060fc03888388003f90f18e0c0dfa0dcc580700275319748e205c146f29213a80bb9ed238797051870e007f2c683e659da83e65b8e1a0e165b8e180e140e123870d33e38619edb870b008f070a13,0xe100e060dd034492471b071a0711070f07290728202642419935fca402a0d862c72735c7262c392839201540380039183911ae3909678954eb0cc04082c6ff0720071f071e071d071c098e32030602ee0e3600fe0e340e0e0]) (by decide+kernel)
def stopd8_18:=stops 32 [0xc9d179c7f8874dbe52efd90e27f2cc40c10c74c820cf9f5227e8104249a102084914acb0d460fd4fe4ee3f14d2f90e8ac90c123fb271d5f56b45638ac507e605910208211f74ff]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 154 1315 [0x957baa6d6c39786ba398032e8397832e0ada2fbba6d43e397029865b151cb835d1968d72c7eddb9fc3d3d69ebe08e5a53f071cb4e74cdee36655e37dbfdcec6f37ebf58de6f57f6bf5a3eee2fdcec6fa76e33386f758de8cdae3e39596c51872c1d6c56bf0e56078f6f5db771fd6ef6d9dbe1ca17e75b0fac3942fee39516277,0x27f776f9a6b98e620669a54d6dc3998399039703989e0f608e542b8468deb6adb570]) (by decide+kernel)
def stopd8_19:=stops 32 [0x3c3c9f582001a74acd060bfaa47f70056135d1cb05de8d094a285a164408211d1584c8c082069417f209f8657c220c2fe59b7893b0d2c20d9faf6a2eba7f1010680fef]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 276 1843 [0xd5d04f4f3bf39cf5172a8d90f827a7863a83cee827a5c49de5ccd0791d8fbdcdc839e39b2efc97dde08374dfb7a2febbbf396726fe8d90f86260377f9c1079dd0c4c779643ee0cd9af9b9322f9bad8c6e5f236777630735b762e9b3d431519c7b3beb1f77076f70e9120eee2ddea2eef4f59fc5c58736b1fd5dd377d63eefa87,0x2ff39c79c9bde3344ef1ac9d1d8de46ef35bc654745673e4ca51240b214a56a4193b7c9b992456392a93c9ce727d28d20b8056f9c83b7262c9dba8868b3f9c893676e8b2ebd6739d4bad44f251373c73747e2ef0a30011c14df63e7752f808e05181adeafe4be40fdaba6e5f77fc73827a07c99827a1783e2d8c1f04f4064d3e,0x7b526591d]) (by decide+kernel)
def stopd8_20:=stops 32 [0x2949e4fa99012df79673f942e35bdf9c0220410b7a640410a85c63f8bda5e20287ee825283a28989e025bda17b4fd820078b78808fe5910208474b7a64047fbc3ced]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 319 1912 [0x4f9de5ee91ce62e9309f6739c502404309fb53897bfc0cd24a3ef2d724cea75ca2f1cf88a4a26d041c77b5b75cca739cdbe7624cc5e18cc7631cd6f06a3d18e5e0888f008e0a6e5e7752f8444731402399f57c3e11001f148c1f0880061f6ae8440179df413ef31ce6cf8b39c9b440433da97bfc0ed90e4994552d7f642a0339,0x596e59ce6a3d1772f1d8b89e424a0dd5776212515ff668824a16246749c4d13041a0355d20b820d08d5424c0433362572e2564c9c6b1aa84981b2046c60364272ae81b26bf449a7d948b46d041c4a9d708ac5e31caa7c1349e011c14dcbceea5f09a4eba80470b24ba7d5f08240f95a104841f14b24c1f08240611f6ae841217,0x6be4626d2a808613189c491a11f793c9d4b8f25534993704981baae8c424c2bff651049818493499d08b8aa4e24ce036455d089380d9339c839619c0e]) (by decide+kernel)
def stopd8_21:=stops 32 [0x6e47f8874dbdfde53243850fe01bb964cc0874ecc905fa990710917f00ddcb31d2ff64997b822dd47f60db5531feafed00c40c10c4cc04bf4f5e63fabbf613750d966c3cc8ffd]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 232 1912 [0x53c0343ef1ce38f0020b5e9a3ee99dd358d1dfc0e11f70364c7c8079a15ce6ec4d5436add3fba50fb63a3ed03ea12ab8fb23a3ec03e988550fae4a0c7d607d51da66dbf87d407d03c9f77ab5f547cf35f0fa658913a56c48852b6e43e583e9014903e883e803e780ed0c29235db8f9c6b6d63e683e6043e6843e509f547cc152,0x1e200c6480922ae1e1c0c7499c3f319c7dc3dfc3f283f203e984c7ae2424d8fc42a8457a3c21e9a3f1884d3a28f5a7b3da6f39f94e80f0187e239e7d603c028f560f58783252a9b37b17cdd51f841f78547aa3d9effd00b60befafc3d38e80b603b42ed01c736b3629ff43d49e753c015e9b063f083f019c7df0d931ea01e085,0x7ec018fce07fcef1551fac1fa81fa49e9063f403f39153ee79c23f31ef6cee]) (by decide+kernel)
def stopd8_22:=stops 32 [0x7325ea008a53bbc00419fbc0019afbc00118f000c6fed87325fa008a53fbfbd26484b21fd53003772cdbc49d033ff4bfb61cd6480fbeb44c6810b13faa6005ee21036f78202d591f7d1b97f]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 310 2029 [0xc4e2e99542dc4138ec73c54f9d37072f962ea7ec6c58c9d89757fa09755e93bb13e0fa52feb17ced7c2580047325f37238835404702582bfe2b3b5f37f1008e0a31773d7c5849d095f96b46d7ba74e25b539d2189c5d716d45f15639fc4e93b993e2d683e2b441abdff9d2dab5c87c246062b106a87c24601f89df633a1230ef,0xfd13e24e9395d4585545d2ebe8a39790fe51ca2a13648c94f890a2aebdc93a0124017c750a41ac497cde5267fc53e2b68365567f72f91b947f718a74d8e3253e4e56514f4e9b4a04dbca4f04f88fa2b6a5570793585c94f9d23a8aca17974c91362b47717143faaed894e5cd0c4ba4ea6399556378baa727ce2e9254b8baa4f8,0xce55f39cba0af06f415e2527995556f61662b66de59094ff14f88fa2a29dd328a465c7df9b929f3a4851535eca4f24932468aaac72e7158d95fbf969f3a4951574aa04af4978ff3129]) (by decide+kernel)
def stopd8_23:=stops 32 [0x736151a341e68d4a9191021444c8093317f01b1b7951a0799e4fefef797f7f7845b03651fc036d4cc04d98496793e881a504fe419b866ae11810ec24a0031bb8e64f5]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 296 2034 [0x410040f91c81d08141d203820342e920206094f23a88fa2f0990017c205035881e0bc81d080c18a490a066f18a4c82405f081c081b1d069f0617684525e40b040a862068202c3629032324ba48d5881808173dc814081608151d01b00a982f2050373b1014101218480d8054c100e334cfc92a24e88ca204c017c378ff416bb7,0x1884151654dee20b020c020a85482f03905c105a10581056105439520a4035020a00e41384130412841206fb39537a64eb710461bc8222caeb4c93787683952084d7f1b52084d75f58375c490d59c35bd3badd753cfd2db4efb4afc87a222be3a072c8202c40c0409040898d72489a4fe3272c81f2c40b840804079dfaf49154,0x714b47ddcd20d4b038a2a1e50714f3acee41e168faa1d5b883b00d4083a19f8c41c9687281a81a419806a0a9b5dbd035071070106e43940d415b106c430e681a83bf5aa41b1655de5d7e770ed072a41a96c39068380d415359de3eab9986d0b38b1a1aa1cd0b3877eb548332dd554ee4190ef20b05482b2c1ec41486ca41904,43]) (by decide+kernel)
def stopd8_24:=stops 32 [0x199771c5f43a59b860b572f16079c26ee1d29f86095f00d9d33011e542bc9dd52000d942e70fe00f36f7f7bcbfbfbc22fea5e1b2cfcbc50b9cf2322384548036239b1c851a71f2d8d4eff]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 216 2086 [0x855152150704853085225212c2124b10622a42884280e5619bed275859e10983aca909e1bc84e2d275cb65484d084c1987682a6909658390521a4250418842496545d9eb0f80161090108e5b0e423041c9a5d108a2a42201c8430842084108401c16994cd68641f841f041e81edb82d31dfad5b5cadae74aee41e0e20d0b2b9,0x71212c0e43206906410c410542a434043080310427891219c21800218213858caae434043384330690ca10645b983d88640d218c064311632a43086f21807109610541b590be10bc5bca42c842e99e1892952170216c2168afebaf77bb2a6b2747e310b2591ab60d7c85425212854df0c85408580390ae10ac06c4109a3884b,0x9fdb0e419843596d643506f21a4d79dadc868086108510a243384300428]) (by decide+kernel)
def stopd8_25:=stops 32 [0x579bb939a0979e4fee46bba32a3db874aee182abc644082105fd0bc503cd14c4f78439757231fe1232a3bf77f841d29fb4182afe44708a97740822120bf8fe511320284f7]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 321 2156 [0x9249b7e6c0310edc12018878bb5b1849615988b0f560218c791e8e6d92baa14ac93d6c56511495358edaeddc16785973e4d8b2e03e4206e28db0e07c9e28e9596da9380e2081d8ce0388b19c310db0388f1454ab83594f1899d635b4f0959583925a3eee6903922a1e50724275bd95ca0d184e35830e5068c3430c1a315b7d76,0x7e358c46d932a88a72e9727172440f90c7a57a21c2cf080f91c51b6a512701c4103b43270c756881c418957178eb29e11449b2b06f4b47ddcd206f4543859e1037a224ebb7b2b20678266852ea89b439419e0db0c61833c2b6e6d76f67e41c9026dac8de50edaf3cec6fb7d6031044f5812c545d6d76e03100311b1632ace220,0x6a29f89561a4db1a3a43f921edf52691a3a7a26c6d24d34fe4ff4e30188237db5db9c40961d6876fac09600621c9156986d5559d71e8db20310685174a7dc1678594e969aad93]) (by decide+kernel)
def stopd8_26:=stops 32 [0x1498fa016f4c808c253fb84fc02df193f4c8087257facf0fdd1a42998ff191020843a74273412f4c8bbbf3805dd02085fd3202bcbb9d3812f0fe4e6c12f6ee00f39ebc98ff7]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 251 2096 [0x8b409eb22e071158116e0ae0e4558ada459845b162269d22d422bc22d070a42d58ce091542aae3eeea988a92d26459845906916213864c8b008af1d0ed54d27622b80915a1322b087693f59c45490ed22ac22a8348a90990b00c43909604485f0d21546890ae10ac144e24530690bc4aae45406914e10a82448a603d884b08d,0xdee76467012b02b88b70391962a1b104680e233822cc233c748ce08ce1c11900dc2919a115e19c45a046604650a915a2b348cc23e4cd69322cc22c8348c908c909c32645804578e876919611941a4c8ac08c908c908c808c708c62d23142310230c2308230422b426e230022fc22f822f422f022ec22cc22bc748ba08b908b7,0x711bc11ba182540191b82a46d846d12d5b48da157646c046c8031046c00c8d70d23582350974ed0c334d60eeec46a8691a84b234c34d6091a238de6f2218758de0310eb1bc3d88d21c1c8d1]) (by decide+kernel)
def stopd8_27:=stops 32 [0x1830036f2899bb843a762fe41ec1bb3cdf6b4532387887fd320e2124fec1b7aa6eefe77fb806de99bbcc3023c12e7df5c0487834d0d663fc1666eefde1da791ac47f32f4265740478ffd]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 252 2269 [0x20c74b93739b7289c4c24f240830cd1a8e44c0ad8aa46852b020c00f470734c0418685033346ca9bad0f4f135dea2ad88d561d7846b1aaea92b62ce61945e20488ac3940913c5624e8c6b95016ccac5581225952242883a56c69167565522ae7256d5838c67fe0e460cfc39ba25533a7ea872b383be15e9918d561ce9ccd4c95,0x31c4d4ca80830c9134c56c2914090eef45360ecd5872343200d9f87b6190054124ad1aa87cef635de9da3f634d3583815c1a0570ad5f31f7754ba30e502b8f19f56235c68f815c00f019d44d559535a3eefb15431e272492a57c468560395b34f342b00ccca6a6ca9bee881061a6f89874a81061b9c9b0]) (by decide+kernel)
def stopd8_28:=stops 32 [0x1c36708c08761260c6de29400736d7800833f7800335f7800231d0c6fe298397e806de24e819ffa3c8d152a042c4fe00c20f203edee082f347f7f38028dddfbed1e45357f]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 373 2310 [0xd869e57d3bab0974a1155fa7c2462aab0c900646870c9033359e8d61363550f81e91ded8707a4b19507a473bea1af3b939508db0d0cb09b2be57658a8d706741b21dd6ddee0ce8ae9553f9ddea7ba550e07886eeb6a97e9fa011c03c4758cad7c0f13ce565572b646a6404181d3e1db346329793cd3a953cc4c52a4aa78c49d6,0xa61da94bda362b183189c654fcbb49b2b6d30f52b97d46cd63865148abcbb89b2b11989aa1d557409f17531e23ab17f49cdaa36ebc3f04f83114db671cc49e3f204f824f28a47c9dd47b69b2b3f0864a89b1f327cfd41a8fbbdc4fbc495609b3460f1f27729faa9e310fe4eabdeda6caa7c118326b2be175720fcc19aca6cae6,0x5d2acd17d8155936d209f1b5245519951d5f5bc13e02192e29ee4e9f66d87d8114ec4aa01e885210c8623655744904f868bc6d9a19149b0ad42d6954b3908649f9472752c526b24bade10c809f046389715b88cc6e2a6d00be5695ce5267a421931a7f24c0af754dece41db8230673eca7482305baa08c1e955c59789326c26c,0x31ac4df44afa4b394f088c6e29d2e92ed2452492]) (by decide+kernel)
def stopd8_29:=stops 32 [0x65ebfbfd88e9fe2158d3d85a97d11d1d1f6f6b51fdfdfa4a408ea3a164c7c69c953226c868fed3f80e8ddc4750598e8fff40498fbba198fe3e2b7f23c95a602569a8f21da87f08961065e18e7803d90fe7]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 173 2361 [0xd90972d38f9eb9c229c36415f7861203f732d739bde1849a86d9f9f88dafb993a6d4d9baa3128fbf0a4959e541e62fe8279d00c438279543318547ad07089b81a630eb36a3d28d372b3cf6a3de9cf5213d2adf5ab8328fae2f936f4f8a403d003d15f19c7d917e92892a997c932807a4a91f6c6024b24ba65f34abac4de8e32,0x5ed5dfe15dee237b575deef3baa317da978dfdca39f9fbeb9c1f3f7d7398df5098be6fece1dd366fae73616f8a9b]) (by decide+kernel)
def stopd8_30:=stops 32 [0x2e5b797a901366fef9084c2e53f6b915ae02069417f209f86e897c89c80197a7708830ffe8393e8011d468ff447500158d2b5435b874a48227432f5fdfec474bf9640dbfd2fe39a7ef45881044eff]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 125 2367 [0x2530252825380e4a584a481253425300e4a584a501c9493dfe2520f7ebcc9baebb174ede25200c50f4725144fa862817928e789461d37f7b97f9fb9bfb38b2514ce512510f008604fe7ac2f5b04fe6717ec9433d6462fd6471ce21f9c7d75c537a1f894235aff85fcebb3ea2fc4a0831f1bf73250408aafb525f9b145d9d379d,0xf129c129a07]) (by decide+kernel)
def stopd8_31:=stops 32 [0x2a400bba04103328d761fc0366cef9084c6651faa400bf882095eccfc3f806de08825867ed93fbe20947ea90005ca3938adb0e05c97aa1b4856cafeff6817f7fb108511320220b9ccff]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 140 1360 [0x312c059192be7895e095d095f095c03a7d12bc07256c092ba072570256c254425680e4ac98cde4ac16312ae0725502540d7eb6db56b5254cb56a5066d760f6b3bfbced5dc7e255877895521f9dabbafc4aa01f7254c74392a47b4fad71f0eb0dde3e0fda7d0767a7d03f73254425400f6e9f4107636a4a781f4fa0ba4a79e277,0x312ca59d0e3d5d092ca3bef12c612c812c612c06792c427fd92c21adafc8c5]) (by decide+kernel)
def stopd8_32:=stops 32 [0x464fd020844c808bfb060065e998095fbeacc7ac180197a65109826c7c7ec1002de9901185a57086bf1fc0125aef5be08104125a17f87f00496d9daf50bfdb27f7c84264969f9d48add7f]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 93 2406 [0x1aed8ffb36cffe97f47e1fb36c7c23afec8924984a84808607d4bdfa984a94ea5f1f044636e510fa91c750a94f47c519790fae41eb60846c1c8a3afd8fc4a9795b7c56ea4fc111894424513892475f3ae12]) (by decide+kernel)
def stopd8_33:=stops 32 [0x59bf82ccddca9d03b5b2df5c61fd3301566149b64fa752886a9fbd7b04549fbd7804fc8e4e85910208474851132024cc8126891322384fd823f7807cff]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 262 2422 [0x84cb0e932a131e1328389933c05a1af5c0bf25cb932413223bc7c99003931e130e017e4b876f9c05a04c39abb02d0970fce263826342630262c2628261c6893121310130e6a4c2805a0ec9861d0e4c284c204c19e68cbaf3f854e13044a4bf04be9ac9810980000b02a7097f35c97e097d097c3c4bd852c5c3002cb497a23fe2,0x4c884c604c5002e84d684d616eec9ab005d35ebcb860c9aa09a9005d09a809a7219348133a78997098b350174d7d6efc4d24d304d29aed269026842658264026242618268cf04ba032688778f934279d54384ba6beb2680f03f60b1499f2d267807ec9ffc4ce1aba0fd9afafc4ce84ce04ca84c401c99b099a09993c4cc04cb,0xefb526180e726ecd49be09bd1dcc4c281874c9bc2c15090e4c21e26ec31306043bc0caf4c99a575561ce0657a64d52ba9c5c4d884d804c09af6854e13746bd726482638021c017426a826a426e426e026a826a426882678d7c4db84db1e2634017426d426d026cc26c879689aa09a49a909b109b009af3c4d704cc]) (by decide+kernel)
def stopd8_34:=stops 32 [0xb13f8860c0060874dbc38d1fde527f7f3806ee598e8a37f1394b4d96fae70fec1801b7966fe51b2f74d5ca8d1b5a647f60dbd53777f3bfdc036f2cc74bfc1266c7ddda221204d82ff]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 213 2495 [0x2087e930c750eec0487399d2498290d30e410fa96b6778fea1c0822027502080f0520389ae7fd4964d810438a5ce72e133533d34530ea24082242a31c7548e54f64810634750c082003d1c1c223133474e533937f810427e8955d24a3af88daba48488a7789d36ae92121a8ced31f0bbea1cac6d53f69430a4429c15c841ea1,0x3c3133c4e3480aa0abf21a95d7d6dea4a225d3e37c7575ea4193a5e08ea1de25cf52ed8934750ef52ec899a3a877c974aae4ee40822dde243844a22ea0dea4052054e40513a5cfcf121f7274bdabb4863bc4f9ea7f25f275]) (by decide+kernel)
def stopd8_35:=stops 32 [0x39e83e2b7f26c95d21fc40d941836f1034a082569a93f844b0832f0cd3f231c36708c18dbc52800e6da413f0c97dfce01836f08831093502cd3f802cdbe927f60c2c81b7fa6cff]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 223 2390 [0xeb80edc9c609ad1d83ae1bc4e284d60e457a5d74fab9356009833f13c213540b93c013ba6ae935213c013b66a0f511c1ea09db1c6664d404bd1bf83d447b2724f277c2778f3b93ba7b533bc4d391f0bbfbd83934c389a51c1c9d409c40daf89a43ce93a66a4d18e755268875dd527702764f1342381f89dc09a009790228495,0x16e01e84f504e68e1d79c5a949cc09b31c4af2b93d06a4f284bf18f183279c749e409e92dc97d09e809e709e009e309d709ca35272407a8f17b9d83d4789e31c4f31a989d739935e12f803d438d51c13e3c4f284f2016404ee84f19e27582720d49c71cec2c809e30c4eb04e59a93c4059000be7326b825ec0b2071ebdc2193c,0x2604260027a425fc0a7f5db26e42784749b81d26dc713c23ba936c3bc4da81307f3a4da00480627ac373c9593c4e7]) (by decide+kernel)
def stopd8_36:=stops 32 [0xecbfb620fac98fbeb4802990710927f00a0499bbbc0412f58fbeb80896d081042fe0888d773e30408217f0419e9dc00b4a11a8000954702545751a1834408990104aa30364aeb7f]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 302 2434 [0x79142ab84fd99dd627cc27e827e427e0f2289f709f63393dc05cc13ea13e8008603f81ac5f37d4d3008603f87ac627cc2f9ba9ac69b93e067f7821879d6f7ea68218589ef3c8a767f782186b6ce6821813da13e43bceea21b06eece4f885f09a63727c0cfef0c98064f79e4538c4f719fde1930ae1b1b9c32609ed09ec25276b,0x3d2c4f61afbc0fa1534def03e8f58d3607d1635c2ab6ed2830b6614e941619c2e5d5632b6ddef54d27628280fbc9facef7aa69375b0cc8afaaedc19906b6ae0b58c7633ad85ac3bd5f783c838d6f783c86a683c858a090a080a070a060a050a041c501850106f623005009671ac9d1fac8ca0009ff09fe09fd0ce0b985727f0b,0x62c1b3fcf6c3163cac3163f2424f80a9825f37b1a0218100062f9baa50686010c0800f1a5f37283437c19619e4f7802d842d1a1610eb78336385841b99b0b082128d4fe457a1b512dd9cc6c36a086a020c35393dc1b37cf62834349ed0d87581b4c0]) (by decide+kernel)
def stopd8_37:=stops 32 [0x78083ed9fbc0471848939bfaa6006ef199f966085ff7025d7e826c34076dc4fef001067ef00066bef000463c0031bfb61d597e803b547f12740cffd564179a042c1ff5902ef1054a8ac10eff]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 256 2307 [0x80bd0285434a120bca10013e13ca0409f933940217cde7e127dceb2b3fb97ca140dca130d4f2844017c283c08649fa727d827ec280c27d416509050886940413e84aaf8ca100a0f0db7f1b941c2a6fdf386841b99b0d0836b1a2830b049f13d37f141c395b6195869416597fa451be76abe8d71bab9fce0a2854d71bc66f9c8d,0x6d3bade03086cc107ccdd41db4cd94400435725dbc1b8a1d026069c3570970355e9379fa369ca1f0a1e1c50e9285dfbca1c0ddbca1b2183e66f52868e729bf7943273b4dd30bb28242800c60ca160a141da7e534a0809ff29940e13fc6300a82854284cb62d5cd281827f40bd04f8e50289c9fa09f80bed943008c0142e47285,0x97ef2884b7d3972dad376cd943e143814361fe17206d9de76805b33c06102e40d85c680b678a210a1a005b2c50c86d980c2143c17857c199a70af806cfc6f3d4]) (by decide+kernel)
def stopd8_38:=stops 32 [0x70cddb0460c5ff7072fd004ea80b34fe02333fa49fdc33f54c00819e93f8870cfdb2c607ab09302858a9801bfc657f702d57e885374fe1c68fef293f806ee59820a32d276b8ff]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 205 2594 [0x26536db84800b0bc824d84ad808e15bc621018422ff9c6d980c21891f8d361b641f28ac72202781851e34567004f1984d845a26fd112a7e37b128801618a24227168f337e8891ba7eb7973b4198d84800b01dbcd9883cfce2c8da1b61fcc30e1fcdb3f8777570432c34c8d953189795374d8c65cbcde69db31b46cc0780db3a1,0xc74de26ea24b5d5bc7c89049749b4e1729e4fb4715a84ecc8de4bf217299367148f965a2f0923c9bb4bcce4e1fcb1d00d82b8bca41edec6c060083e3b1b96461]) (by decide+kernel)
def stopd8_39:=stops 32 [0x15ea1fba358af31fcc35227f5e23fb040061ab7b65826230d049fd227e810424aa36486c70408215953fa44fc00c4a5778aed0108086253ff243c54fe826a5fde0020cfde000d70fdf]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 186 2619 [0xdefbc98b567fd62ed8f9b535b08b2944b4594966b87594a614a40b29442940293c9fec5270524812920f6ae8bd73ffabfa9b60f302934094981492185f9dabaef0cfe5258525052480ca4803a9b6083ce63291c376f2910363b8948c041e7163af7cb370c0610ddb11f8d32914976f8ca3f0adb7b1ba6cc1c3c72ca3e08dab8b,0x38994b814b6035a3ad6fac06201ad0a5a1d6d61371609b872aefd7af3fea043802e9e29648f94b0580bf358f816814b214b007517294aa7ad2950d71fb45f14ae3b3fda2bbca563cacffaca553c617aca54359357]) (by decide+kernel)
def stopd8_40:=stops 32 [0x1d065befaf00919fb608c18dfc704fafd007568a49fd22067fe97f7421ea10919fac2fe16a13ebf4457ca7f7f7949fd22667fd93fa404cfce2122fe01bb966fe12e13ebf4157ba7f00b7a6404456ff]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 207 2653 [0xe6b7a03011fd9ffc8c3eacfe8d5f432f5da1e600f1f953090abe9fc04f0d86002fcca6dfaacfe2d577cfe19fc205f96a3b75aacd1aa108cb940b435ab69a484627f8650679b4b35405b02c0004d19ab1c2c00ccd39b0b00d765539c4fa1b9056d3c61543720c9cd86e4346e2afa9ce24a7f37d57d572ae4690c4d1fb11b93595,0x298b872d6311f55fc2e5d306d15663d1975e4405d2dd125dcbd30886d57d3f92a9cbc2e713fd1d3a4497db2cc720b9ccfa7168dc7c5e12479f63ba3f31f00be0b94a3fe90b29fca3]) (by decide+kernel)
def stopd8_41:=stops 32 [0x1e0238c248ea737f60c00ddcb30402cc7dedac4408a9d15fabf849a3f7a44c88c10b2fefee092bed0a9cff0ed289dc424ca3f8d2b3033f0ff57a91832fa0bfbc004027cfbf]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 197 2642 [0x4654105409e2a0029fc094fc14fa58c8f534253e0e32329ec758d0ea195185d8650cb6d42ec05327ebf26eaa8e3eb9f07cfd3f47aba53d053c853c053b86464c52e74a85194ec78a752dae7f98733d14a930a309ad842a702ee7fb4253a068d4fe53a12fac08727f96dcff2f594c65b5e52f4ca6f0a6c2dc65341e94c47adaf2,0xa7c3c7fe7f8a7b2dd9d29f86fea6db4fd951a479ad80924fc0640a751c53b1afbb7ddb37fdca7d0dd5d97a950c580510c02784ca8c17e545962a282a24973f2a20f66ea54291e543962a108e8ec6ea8ec5419a8a54305428542054186]) (by decide+kernel)
def stopd8_42:=stops 32 [0x19afe450060bdde00cc10f8e002c94fee872fd00598da9662c7c691b481ba598b0bf88cc58fbdb8211c51fce2814ecc7c6b117b09961c6125029d98f8d6220b5a8104baf7cc132ff]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 254 2702 [0x59f83e653f013c20144b3ad8b6c3adb4760ba6a3cf86da4558badb566ac6c0249693ce439b1a50da4f534231d7a201f8df4a925fd8acb16e9d763d1b6dfd9beb16a9d73f39feca29525ae463cc56b63120190b6797bb24d46e2c13ab7ceba71691e721ce7393829baa78dae3914648939c873a959dcb2ae43e63807e4fdd28f6,0x4b38c7c44502e0b5357f6ed6c9c05212202986939f95b38bb0529fef651ec9ca3f29128e910dad27ed3ddb49a7af38d8b32c93d898c6dda6b2c5d0ee53cfd6955c8393a560967c9d353e3967cff5d6dec1ea0bc851f1cd4f9feb646a875e68e3845]) (by decide+kernel)
def stopd8_43:=stops 32 [0xb0342e1431b5fd4e53f13d57c5550a0c120244e20022041012e87120710927f54c0009bba641663a5fe0933770910974fb602862e8712092bfc286646828d823f8008963c00419f86ccdf]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 271 2697 [0x94d3d2a6f53daca95a47337d2b44b1aeea87f7847415a0159e33e66b7bc23a0d54ace0acd25d5f79b0cfc065660e2a403619f96346500d86780bf7319343151e06785950ca402782d80510aca2d26565001f93f3159ceafc980a6132b2876d0cac41d01484f4e5957a3a9c9deb4b2e56409cac31d2b2cb4b94abc1d8f207eb53,0x1a9bef2b500606686b7bf5369819a159e59585ec5b5305ec7bf577ac6aaac32901f9c6b1a1306522a030856a8acad40dfe6ad6c05b02a339ea2eae56981cc0f9d859953795f6bacad2392458115f34860c15987ade7b30c18e66542c335b32b4c3616186662c006c2c301ab6fd4f632a1c360003d39aa1ccced5857f0d86c019,0xaed2d5865a03f3ac69830ca95032d155617b9ee66b1a54a017b8a82fa15aa03f79ac0be9a9befb417d0ad02c56b]) (by decide+kernel)
def stopd8_44:=stops 32 [0x139bf806eeffb2cdfd031ff621bfba28dec4e52d27f38c9c999d8127738938bfaa67e6ee5133731db4ec40883d0710917f00ddcb31d2ff9899bb94aa11d8241c4fe095377982d6fd]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 274 2766 [0xfc05f47b95c67809115016c0afc06ec1c7b662b8816103615f9cd54e2be9e85e6032b8457385e63bd46160c36179856d856c8aa715f02b8007cec634adf2dd8ade0d2b602b742f9bab9d58662032b70715b618d0244666b1aa866215b47bc2f93c0cad934da095b005f22aac2f005192d9aaea654395ae7bc23d353403d3de56,0x5d2bbc31b62bb4d428cdb67fdc3a95dc395930afcaed0d76c12612bb0961c304ec1f15d658d2ba8d4995d200f437f9ea9b5b2b54ae80ae7356f98ae70ae90ae80ae411aa12b98f37f9ea9b5b2b2b94337d56ff3d554ae70cdf46572162b987233056658dcfa3378ae5119ac57219f555b15c215c05b1614016c0be82b70f678a,0x75bf6f73756fcb08582612bc874af113e1da4ec1d4d08e4270d36375563f86c6c72bc04f0c736a695d406d6a3d6d6c3698556ce8]) (by decide+kernel)
def stopd8_45:=stops 32 [0x1e0238c6d39778870dfde0858c74142c54c00bddff620b28105aa0e2124fea9801bb8804e8fbdb469abf871a4a5dc6acbf9c64e6f600137309947808e30924e28ff]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 311 2795 [0x3d28a2bcc31a8fc57e057b9ae7cafb0afa2da337ac135db66928c2695f215f038d2bdc476095ec38c8d5e76095ea15e815e603d8a337a21b00f42b16d6d59b60124027cf7b2bb49dad1c7e3fa7b14bb1c2242c579057819e13405771eb5a2db0bb674dd73d3c3693a6cd31ec29a185a40aeb5b2bc4095de37c7e02484e0eb6f7,0xf2c180718f1abf741c615307587693f04b0500640b02356fd89c3b43583d62c086fbba8435821da1ab18dc6e7ba1ab0a8750f2c1009606066c63704d4ee866c2aafce0d50543e37ce34b021d0f8b0135779acaf9bf2c002be42bd8cf2bd457c636de0fd95fe15f01b68f07cfc57a1e9adf95f667fbc336795fc1becafd0afa2,0x6e8d45b37e5801e74ff34281ba058715cf778ff2c2006e8b1aee783742ae0ea58380e116d5c5778df0708b7838403f58d2bbcd5be0e116bae0fd42ac1c63d600fcd4d669b1b0718545863d0997f6]) (by decide+kernel)
def stopd8_46:=stops 32 [0x1bfe71939b7aa6002cdddca5159c8116a424593fba14f2cc7548b377741bac19f2cafea98017b822c80fbdb469e839a84fe8d843d89013085d1e020fb508404166ff]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 266 2824 [0xc603f4d6ca6c9cd81fa2a2c41ea703f4c69d3c20d581fa38daa47d348a241c19a2670132a10085cf26903e66f4d08aba83fa00e237e31575cf08e4bffd9453aa8dc59f57c412684d946a851e7d5afab60ea8cd60bb0c3b79cd10cb68408035f246db436ff11b6b44b5d5de083f58256f0fd6d6860a036feae743051c1b5bfa93,0x3cac0b3062aa79549aad2273c0b31a26126da84d565129edf0db807cec6ea1b998dcf1cf8e1b980d586e63b586609749a9d3d50a561a20593a944c6ab8760ca6a33582ed5e79a4ca273e3861603e6ac30b0df5bc1944a7f82aa01f356155067523e9aaed26e3ff3c9a4d2b130b78c6ecf8e10b7806ac2de1c4936355dbc0fd1]) (by decide+kernel)
def stopd8_47:=stops 32 [0x90136f0fb5fce24e2dee17bbf9c02a6eeff6117f18bd8a27fd04390710917f01f97b823554695a4bfa4607dabf04132c7808e31d1264e6306fea98ff7000a31f3f9638ef]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 359 2837 [0x9b4a2946baa8acc3326fd3dc41b334fff66624920308e9ff68499e5a27f9009e121b5ae40c99fb0134af235d4fe8aca4bcbc84404f3e2ee5b404d1d4f6f2b6227f8ff5019027009e272b436072a701903fedce6df9c9fd59941fb2d4dbfd38ac8065e5a72713b9436d9bf4c92ca8faace28676058904d2158166596311cff64d,0x47b6948b167a23b9681121831d3dbc48d5d6eac1f781327819adef0264d4db013243940a33dccad2c30fe4028cd4d2ce80a30b5aab7aa9b5aa2b7a2fac2aaafd675aac98328e68aaab26ef137cd26aeaedbfd4d2668769377b5b1332b27ad8a311701801144954ca1b7de71d8dbc8aa650bbb79c419f07e02789c826d067c2e8,0x2bfc22694ddff8e5c1dbc2162e210fb4b18b348720646ca4d81306d5561630f44782d0260f6c5d69204e960e5cac24cdc3b489d807132ac9e370c66351cfd49dc48d57e2b1b5483cb5340890baab17a49c80890bc49e564a90f01a00224d4d2d2938112]) (by decide+kernel)
def stopd8_48:=stops 32 [0x60a9bb8b282468564bf844b1f6e41bb866aefe70936eefe74809842e8f0107db251777f39c6eefe79cdddfe611bbbfcc63777fa8a5eeff50039bbbdf905fc315f000824cfef]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 581 2893 [0x498b2f534d1ac2c8823e06c09900833dba56c9f2ac8d3e917028c2e6fd21e1fc805185a9a4d51b028c4896b3251a562f480a3003d39aa1cc05184c754c14adbd8590047b0d8146180831521634f53d95815257b3f3affa8da587ea699140548eedecb7fa7577f87da5cab01a49603d9e06034931b4bcea6d8c5acfaaf2bb533b,0x112114ea6d8bd2cb9490112127d848786be01125c53ea695f4044966aea7da2f164cf447d0ad2408913ea695d56216342cd8959037e314fb48ea691b06fc98f46cd254ed4a97a9f39f3f2375f66ea51eb1cfd1b07682a72a017c1648f48c9ec4ac8d0264327c81c84878810013267534c6c09936336d12b6c81324b06a967026,0x801614b7154d93dff8c8a36f0b2c48bc55eb48786d35fe16586f20a29ec9a53b8c0a28912b9366f69c5a521c804ad1b29a8595047f3204c16589a4ab895a813011d5648e7baaab0260b18d56de04e962564690c72243c413009d090ab6a69b0274b15374a8b287a23f0ac09d32df4f3409d15b12b26e9360448d956b42510790,0x66120ffa43c3ee18a5ba739d4d02e0376ce5cdad6a0a345963d1200cdfe07e0e3293e9d54240fc18a5da65769e2207e17f988825593b896ad6881f863706d03f056ae5220790403897fb45e20790e237a3c137ffb289349351a53925757f81e42b4b54957752bb4e4079003896f06edc95645d272540f225764636d8dc02917f,0xc6564fcecfcaff8a7535f4da6c3b49f9d8920698601906fea681a6135762603880628ef69f53405200c52ced56b56d1a0ec2cc1ea70314b5ff7fe0492b24934ea6dee02a46a9789b10786be6a69b740549636ecd6b5651a9fb0b2e7a24097f81526c48a659affb78372b20e835f1aa48da4f681521bc87e6a3d136da4b501a4c,1]) (by decide+kernel)
def stopd8_49:=stops 32 [0x16697f48099f9c424e1039e83e25fc24d890129fbd81c41e2afe2068ff7410844bf849b120263c0442ec6c1f6c09961c61264e60b2aa5022742b2c12b66a502c8a8ff7]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 247 2987 [0xd49eacbf05f01670f448315f6575feaed579e52dfe686d961aa12b40712d955842b31d1d585663c622aafd927556e869838d32b648eb9e03899561870e18ea4f24ea6ba18706254251d53ab0b44065ee685a22bad9bf6e449a7fe40d30260190337d5b1740698a8b3419beac9ba1dba9b952069811564ec6b7e6e7ab2646e7ab,0x55dfbfdde9b055cbc1211f2bb6285d013426cc055238a6364e349d8246ecac983f3aff20ea4eff9755c41f2dfe6923420886c1f0059d04840a3657683e01aaf8ade15d5559bea75560cf9695d646adb05f0562bae2564a28d82f82b6ede0be00c9d7546d6833e02f853099db2fc8fa0f108c05f035]) (by decide+kernel)
def stopd8_50:=stops 32 [0x6b72be917f58bbbfd843fdff49685fdc7fd241569fdefc3957fdc092f87d9fe48e26fd04ffa082ad3fbf7929c86d7204daa8385fe54e5ee09b4d3f87d97f90e209f50a04ff7fb041a2ff]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 384 3003 [0x13a0234376adeaa6ed5bd579f892f41e20600871fd3a9a6c10e2ca8b3c7a24280870eb7ab0438065d1b279a88d021c2ae709942b715bb0184729561365276ed262d2234aab0b54b279aac32701d8c5a327b7cd0864e2ae920d5d429c036816e067658ff0cec09a008aaaf5b5bf509a035b5860c380388686d602dc2b7d8dd436,0xf58d811a014c14552f448b008d35b3cd85a2048b0d811a1951680f53d9580ec4baff5bc926d2c3f53514a01d8776f65970134561f6972ae580ca781914da580ca6a6d913acfaae0268cc2ac1cac97afe975385583b364c5084a10156362cf9e890e04187bde0531e066b7bc0a63536c05310e50234f73209b4b0c33e008d3535,0xe42a0d700d997a694f420a8b1f1b545a53d1238082cb1b20f20374f58bd2af20374242bc5628a83c0682c06e8718ef1988b487a2468039052d01ba7ac5e8b40014c6b93b0298207628283c3ed00a60bd63605300468d15448c0bd029806ec1ab1ecb1168c1230360530cd54e2d09e9bfdac5fb9d8dfac808d099d89da0f0cf82,0x19660329eb53cb32064cc52cd8aaa0f099898900ca78de441904d9990b9545a63d123c660d70030853d2b4ff00]) (by decide+kernel)
def stopd8_51:=stops 32 [0x2b0b4fe903ed3f72b0fe901283ec85d1fa1ca395a584a583902709424388d1829c453f0f49a90ca50dc5085d03ed7f7ef099388305453f4fe7021d7b823294b051fc9292a3bf77f7bf241caff]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 251 2857 [0xaa5df85f316b794ab04c475534bbd3501843170e2b0c33652e1895caddb7eac04b34e79b52e148c90244b2a5f284ed5facbde2bfc0ad1ae0edad516a0f5382b400ec009a00ec4b80ec5797c87ac03b0ec04d252f7401d80134b00ec5797c60780d0780760bcd1d97925999b545a73d12406603b0acb3000682bc804d00761d9b,0x3ed2abe867a16682bf6797dc17da2be0cf4013436d0300942f50b3315e797d8782f50beb1501840bd435dda0a69617c6aaac2d700b302d7152fa8cff1a17e93cd17d22a6f805b3cacbe833c2fc0df066858ff5619a05dd86daaea16805f39e2e202cc842974ff42282d01544282d0006115bb2cc410703609882d4824885da06,0x955f7fb5e5c601e70bfcb5fed6d2e2cb17de2b96d0816e078602032f9c71a59a96809e1b0c04b04d2ee4b2b0b68c7eb797705a9c2da15561eee5d5b8]) (by decide+kernel)
def stopd8_52:=stops 32 [0x1015323b0eda0020820f472f06e1472f4c8ec41e84db46df4c8ec37686d94475430f2fe9010499f3f712202245468835227f78905f58e863d23777581228107fa3968feff61a242e8b0d472d04ff]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 258 2957 [0x6bb4bea79701845603912e501c471fe42d1a4ec5fa81567f97e24b7fd8d09aff07c8b3bda7d4d07c897d4f7f995a72fc0943ce0bef11cb317dc00e43ac5fa05f985d9846da8c25f9003906972217e217e05a5f685ea8e2e4020e05a0efd6b40b7021a080c396fb2b0d04f030e1ad6ea680c80682060600c25bcd636d3fc30315,0xe7ed73b34662fe8f2a18fbb83f6a5fc91f0bb87b6a6b47ddcbf803d80ae154603c00571e2fe0465fb8a842b715972e5a032015b8ad8caf5b51972c2aeca50ab76030809285db9092681801fe4251aee5049401843fec681803b9559fe5f912cb809a1aecb922c2559fe0928ee50494b4d0d797ec59583ba7804d3dcbd4d07743,0x77d4d60e5fb805706a3cfaa2eae5fd8132a0f9d8ca87daeb2f9b97f467b18db1b37]) (by decide+kernel)
def stopd8_53:=stops 32 [0x108da9ff117b13965a4ccc4460c00ddcb304146f6272969327f0077b7fc76ca2fb4d6228fc10ebf8f18fb61e89132238458bfbf7b05fc02dff90b2fefee51137510147ff62898ffb]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 263 3068 [0xaa317e09bd1f89537c6aa8c9536c8ddeb05546ccc7156280aa18bc116df8d5f8b675557684aa007e78db1b0954e6a8b567abf20d8d63452755b481bc3d85636360de10fc3f11616a8f53f95d9be2abe464a9a8f39472836d48a3123748f3e0db0c10373db0c10f2b0c100c1b4a86101a1ed861078da5d11aa87c8c5b68c513b6,0x479f575351904a04d803f00510a251349309762265fe7d8448b24c25d689939649a728f21266d404f09bac65197ead558b3eec637df6aad274ff8bac551ac8ec6b1751c28cc2ab66329d0d8c01f84526904babf2b1bd8c53847dab81e63da7703cc5954a4f479d431d18ffa947b07d55b55a45be]) (by decide+kernel)
def stopd8_54:=stops 32 [0x24d891836f3c55fdfee82108a7fc8c60a9bb8b2a6a45695fdefc82fe192f849b122ef00e1bbbfd845fc523fe8e4fe03f37735540b3415946c1bac19f4cc4712fe20b37b0b54cff]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 214 3101 [0x273e807a00e8795ed7ffb76ed4621f2e577bb4aff348dfb7214abbfc3d59b5483c81db3534bd2f159226ea3f282d61e9a1fb4ff274c76568ac12f802c1a9a6010c097cf581c8005a0d2290720547e403ca0e41cfc561f9054c56c9357e35eb5d406400641be6d55b7f5034cb1a131848734230cdb7cc1a32b66873ea9a6b3bd5,0x9776ad5f5943691a6e55765646c2e32d958626eb6862d69e807e3b668e897ead8d255593373f1a413a9fe6b7e6b7fa84547b961f6ea69d4fa11504ef4aeece97b009a2bcab0368f71e54f534d]) (by decide+kernel)
def stopd8_55:=stops 32 [0x7ef2cbf885bdd22a38ffb4776c7422acfc05a6eed8237f7f7966fe21b7ba28c1492b4272bfd898fa81042b5a0c3d3fa409357e983fd1a47348827d42815fc3457b2cd4fe91c33f1cf41f14cff]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 266 3081 [0x47538ff2fdcc410c401d30dc4e3fa4149e61f91c261f061e8efb987827c7d7d6c730d84e299dadb30ec4eec730e8f7d6de61c861c861c0169061b861b09e51fdbc9a798346aef8993718de2ed9839bd6d5768c2ef50641c0bf1dd8c340c290d46ee50865b7d8c3535375b2aeec61416957f566c03f08d300aa3a0279637b77b5,0xabb6fb54e298c4c3cf4504600b5e2a9ede9fed7d84e218982798c4b358f07cfc9f2989473312437374a80a4188a18863a9c7facb312030f874c3b0c1c25f23d4ee9989018881876188418364b6f77576280a418904b51693987a187213311c7555169db550a3118b1870271fd3fd1ec62286220a2d3a61e09f1f5310c310830f,0x1e3158315431500284314c4e3fa7987e2414f3d014278c4905b023a71fda05086290628862806279e31388e9e3fb7814227f93ea05080f98fc0a10c4d3c9f]) (by decide+kernel)
def stopd8_56:=stops 32 [0x3fb801494b190105fc03772cc1029250f9fd227e01771057e962e3f882de01bb966081396df40a20b23a0f54477162a3fda3bb477edfef7e22abf849a3f7a44c88c12315a08ff]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 223 3135 [0xe5afa6e87ef7f4e62b00f294fca83ca01ae00f801ae4b81ae5798bc7982553a035c775e0269280f85bed035cafb798ba18b818aa7b5035c77280f857a7316c3150f4be94c62d0ee980f818ae79398b24b2f4ed1fa7f9398b04b2f6314cd5d8fede9e4dd5654f6eff5e62b8138968e9c23a84e2473128cdead09c44fe02842d5d,0x63409c05231d3b7bc42d21384722374c6702d20de086598cc3442390c652d1fc45e263216842d226263195f6afe029063184cc621d4f8cc612ff15de0d7f82761c298c60003f17ea953be704ec135f8fc574d5f85d1f8fe05089e6c74fb4c9ebf0b8537952ab61b587a5fd85b5bf3b1c7e3f81421b1c1793c62f8dff8c4d33fd,0x2ca66348]) (by decide+kernel)
def stopd8_57:=stops 32 [0x7f76ffbfde930374a31b042ccfea9801bb9640defd21a6a043d891423237f7821f7585fc2858a9801bbbfecb14508a08fea98ff700dfc43a6f6fef290d3ca27f14954f7]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 297 3178 [0x4809e0be0d97f6f2e809e10c57e2dbf6a1749a43ec2c7b6f6d3b0ed70aa3b7c22dbf3bac3b53f3c5b78dca85db4829e9c5b76f73aa847e2dbf3a51c2e96be5fb856fd3f1ad749cbdf3f3eeee734f527c337b9faffdd3cd59693b44259f274d8f625ffbea41147e0db47ee62a6aac48d3ee27d2c121b7bbb647a87dc91a7ea1f7,0xde05809f2d259b470dbad9c3feafb55a38160274f09a3f02c0c88c63e38899f91b1dea53cd8e9ed133fd6c49ed12114e682f2014243487c0f98fc1792c51d3fced2ec249a9f1c5b6eda7fc3b6c353b9e11b62aa10b002902a7b6c3d3a49e8edf89a53ddb0a1b7616d842b1b5d0248f146d68907ce93b5b049232cd032c0b6219,0x7e9c80b023993c826126c9e63a02c0ad693ec42d908929e]) (by decide+kernel)
def stopd8_58:=stops 32 [0x49b777f3a46046043b0930637714dd4765bbbfd4714500274146bdc0044b1e0020cfdd066bf918c1bb8450018dfdb0e28df428c7f808ccef91bfaa63fdc037f14f2c50ff7]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 379 3210 [0x144bac1247503f5a9cb265148da9abcc45b5b0db535dafc7e2dade47f28e514ef1b04b3e51fdc62bfb0138104bab1245573f5a557cd348bb6287975a4bfb132b72e59724e9fb40521fa6c1cf1f8feee33427931d3f219111ddf8a7cd7543f0c882e927619b1cfca7a4d4f71e8259f274d8e5ef69ffb3c23f1fdd02c04fc66c7,0x9bbce5725d989039402704f974d838be900a41534e404e19ccb9ca44c2481381adc3170270d8934bbced6e41cd6ed6f9ce40a40d6f230910102c845c4029940d014866d0ae72ad8b6a092c5a4c03f0c249d5fdd48148433592650ed25fd93939480a60b686110d378bb69604d04d2eaf491b52bbd6772e98c4e369622ed9d817,0x22ea3f776cba60290b1c8a797aa55a6ff772e980a427de4a7296df3f35d96731dd209369beebc7ab422413a7d8d0f4a782422413a54258a53cbec51e5f1349b62fa10b0029044c533e9391adacd4e80a415a4f2ecd40d4b14e62b78922b90a5df739f7277dc0149f1eb168e72092290f77d77750cdecea57f3fb00be166]) (by decide+kernel)
def stopd8_59:=stops 32 [0x3f1445d5dd54d7fc88feee17f7f754821059d1174ff7f7941c68008206ad2c6c7f0e327f71ab3fdfde5204a11d57f18f5df014451302c9608fe296ddc2258fb720ddc31d7005024cfe7]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 219 3246 [0x7284e5e9a73390338c33b3388b4cde2999ae0fd3818e198a19745b2d8bb606063804d0029066e8029066b0669066506648670867007d2ed2662065c8ee502682d8bb64fbb01484e66f92e5972b40520d99bc19ba19b819b6139666a8668866406638792e92661865c066d066c8af4f19644502e0b5b01489666a0ea72bfe533b,0xffe107f8066760ef735b3c1fe01b81fe2d4d3a99dc1b9eeb00921aaa335a3ca723a69b19da19d8464e7d5f7cf616dc70f0e0473621c7487b7a8dc146e0fb99d637d4133a46fe8cea1bea866748177ff84ce8032d84d78fc2ec05213d9253cb6766738673066c09e1940721d65369217603e15f64f6694f28fc9bb64e2fa04d06,0x67819f33bc1a980da3a43d84e0023191]) (by decide+kernel)
def stopd8_60:=stops 32 [0xb1420285d1f1a805ed6303d5849420285d1f1a80409d6100b050d4202d5b7bc10b18e8285bfaa60010e8fb7b500ff109642991002ee2038d3fd8fa2a9a08416729563af7]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 290 1834 [0xe43b1e68306829e33a471a081a0618da15f813b2127c73068cd020d012c680067f8e33f833f4f39dd73fe773068f577dcd199f815f019c679057b81b667d867d067c867c0e27eccf70cf60af81d4e6790e2667a867a02f633cc2be033c82bdc465ff9633836c214662f9633c4d4cec0c6c1193b03bdf3d971a70f10047372c12,0x6938693069286920e09a461a441a421a401a3e1a3c78afa34743470ce68d868d1e346471a3067cd170d160d150d140d130d120d113c6880687868706869e1fa43430342c0e67996276833a8f403f2c5ff86affc699fc37f577dc05327e6768629d8d5bfe5fcfccfd1dd4dc66821e33b0d4d0a33fc684868418fdcd073d9a0619,0xae9a7c1a6c1a6968696068d8688001f8df34d8f2fcd3e0d2b1bf6f9a141a7a67f8d3c0d3b3dafcd370d070d3a0d2a23cd390d383c687869b069b80320bf34d8f4fcd290d281be3f583999b5256d2334d434d034cc34c809a621a601a5e1a5c1a5a1a581a561a541a521a501a3e1a3c1a341a2278d0e0d0d07ea07323724aea46,0x1a800a69a7e4fc5033c71a881a861a841a82019e79c29a801a7e019e03f2a0678176]) (by decide+kernel)
def stopd8_61:=stops 32 [0x10fd0b548428aa050d620005aa0d88204588493f8840dbc50c2d53ed93a1c59081b14b2516461a9d2342c2a93fbc00419fba0cb7c02a5def003a087c7000b6a7f7800529e007438ffd]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 312 3316 [0xa2cd4c15d9d012437dcd4c0d070d4f28ec0d5bd8dd5c63fb353c4e9fe4e6a711e6a686a6069a92158d480d4603e4f039cf6e206a3bf14681ce73060738e4f5e6a49e71a9601ce1a946335244e4151a07386a386a29cdde3418f73739991ab793e1f486a419fc41d1a8e1ac6ba682843d1a1c99aab7859a8c07f10746a285635d,0x553f9dd50e11a9e87aba6aa06a98abbc3ea8759aa418d0c151770aef33bc1748aa35b30ac871aa25bc2b20d500180545a1f3342c21c00db0ac8f2a134286fcdb137d9e0ee0e6fc84af77f6bc6373c1dc1de012437dcd0908ba35395ab855bc00586a709fc4251a96158d7719a1011546c79135beadec66a691fe20e8d4a0ac6b,0x35b3d5d6378d1605543fe0668a1a87c537aceaa1fb78c0cd130577aa2729de51b161ba2eae6aa81dde3f80af3359dacd570de6ab1af3b6b16abbfc6880ada342de81f69d05b81aa458d5fdb0b70e6ef5759aaa1a1e5a5415e0ef662de01f6a5057818d]) (by decide+kernel)
def stopd8_62:=stops 32 [0x54c01195fd6284050b7b7821631b0509660a7a5240dd2feb1420285b7ac40a12fec19f9b79640dac8553d1081cd42c4243fc275036f441210642858bf84e900a7d7bf20b5fc674df10a2eff]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 279 3351 [0xb7e1b0aac86aa716e8f4be6eae70f9ac01819a3a0a06106b3aa87c2f22c60668e16c21790ef54d1b0d5f0d5d00550d5a008505f129536a1f0988d5defdde6af0ecd580c6aa0eff04420b3f9abe5b8e7ff16ae84421abc3bd7e54d5d2d9ffd8cd5c0d5b31817a6a0cd5a3d0f18be2d5d02f435643560d7ed6cfdabadee642995,0xcc0759ff9bfe367edf743a9ace1a18a704daf85705a81838ec6b30ef3a50d6a16a06b2904d0700fc15502145f8aa81d437d50978013c015414d642cbf55daf95b40640d631cdf5403f055f883e2a2abab7d1aaef1ac8191bb5f27e7d18377ac6b199f56beef2a117003618786b0165f8b765b35880308f42ab01bb06ac731ac2,0x1ad85a7fa735ac080166335a835a4b4d6813e9c29915345540ea27ebf28282990d672ce9aca7aac2993984d5ff8d5fbbacfc2df85e8d8e02983f9a]) (by decide+kernel)
def stopd8_63:=stops 32 [0xb2afe2568ff7a915b57f7bf20bf861097c43d3fa46df91421c3161000a14eeff6117f18bd8a27fd10390b13f8011f8fb7b471a88265fc43d421233f74b181eac24a1014318fff]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 351 3437 [0x41df3f8b84387b59fc5b185fb7a757421c0bc3f904440a987f20bce56de155576f38d626f8aab803f35741ac01f3703581adaf9c0d61e72ba8c4e3685d0f84643ab5e2174922f1d168d77d159c00fc4f21d337404f2c41190a805515809e04ad02001f9fe9ce2040000598c8ff902822b14f8bdbc07215a7b4804f0053006435,0x9c9ed9f6b1da198071741b44db5d2e90f9c9d07a9fa950cc0f139c5a938b36c88a440b1aba360b19e2434545c33d1270b7bad6f876ac5c4fc08b02dbda752a43f20458e29f3a4a9272045869aac5e8f911f8736022c27ed4f93eae822c47f1f48b842a24d803916f04584f4fe73b647e2430543e0f8b6307c27401ee4fb57427,0x2c3fedee9a67029a78de46a84defe957ae5024e2a6943b412708df1ade0a6809380cdf6785c712ac38501270dfa9cfd5d049c3785c5151278379ca845c57b3d5db5a11719f7c4eae845c63f2a9dd6f5ae01c8f67180f67b5076f13c62fbda757722dd2f4edb8f]) (by decide+kernel)
def stopd8_64:=stops 32 [0x916315bd1ccc842a5a7f7f7581ea84774b2b5fdefc3957fdc212f9210f4ffa09ff44055a3988043d421237f7f724142873121165280a158810c168d1c7a10897fc8a10e18feeb13f8860a8fef]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 257 3442 [0xba80aa013c00c879dd4055021031ed453640363c5886bc0844040c1aea7ad86bc68741031e171c544a02d0818a66c711dda4532a04f1a829a00aa3a1779e275b70ed17d1dd305745b06c0b19bfabae06c0f38555d3634d4d8c0d8b05dceb4440a15e8940ff82e3024f96b9d54d880d8a3de34575c6ab1d56a670aae7e3b2fcb5,0xc53553638d4d9700803de541eb2bfceeb6b41eb00920d963cd93aba0f598fcafad6812400e478d950d943181c07b5076f53c62f9ba7574d930d9205b30aec0200f00aa3a910248f1aec1a03909d50aec77e3644f74ba0f841e783e2d8c1f083c06e53ed5d083c77cfe2e1039ed67f16d0c5f9d2757420708a7ca914f950278f3,0x279e775080aa3a187a85c4120610a9c4318040e3c18c1a1504f40b9009463aa9b101b201b3079a24d9703]) (by decide+kernel)
def stopd8_65:=stops 32 [0x31e4203fd1c10a9a965a0e83472284166a7f7421ec48610e321f3f7042383bd46923dc21d7270a10ae280934488e16234adeb11ccc2822a5a2f4a13fa3c1021eb0fff]
set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 224 2600 [0x33ce36880f362c35f074a3111ba1e1b69ff009e0a0298ad5d7c19786bd86d09635c456027812f063f0a865e1b407a13653761404d1d0874945015474dd9c1e6cf80cb02afed6c5b7ae9b36789e28d9d17e2bb6013c0154155aba86361b381b3658d9a1df1ae01a027863d85830a86361b327a4cdd0154f4a0279e77502780154,0x350bfc36802f54b4d8103f8d803da868a05fc630190085fc2beb1b1a1afe23c70cda93c6d40e369cd51bbd429f56bed0e00779d369409afc79d369087ab8d8c0d7d03dd09b017015409b0c7eb780aa59d013c08744f809e0b8dd7043c04d1daf08dc369867e562d804d3deae846e1b5f9501540fc61c006d286d208f18798da,0x3bc17f94ed6b81dad36a80b8c8]) (by decide+kernel)
def stopd8_66:=stops 32 [0xb22f7a2a88fff459bdaa8a04fe24e86965ffa2154001cd43e706f743e7409fc49d3ff439a85eb46f5409fc49d3ff444a8e6a16628e6a422cbd11e47f10f27f47ef043d1ed8e91e443d42153d3f887849a1213fa3f102faff]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 216 3499 [0xf237f2b297cdf5b67942cd1d7cc56542efad7ddc7f5ddc39adadb1f14221ec0630ee376146a980c62c59ff17a1f5a5b7d60278b780c86a280aa1bc02782aa9f55d5e0269acb6bbe263fed8be740800220400413681247bc049016d92c0922d68c5385b62a049004001e45369249a4db3f87f27f50fcae0db5135454e14d6095b,0xb33daa07cd1e77462b3a5e9b63628f6413a11cf8f45b7b6c5548df07d6d1031875de46ed9aa1f235422e7d5175720f3af8ff01acaeb0f3c3796bcedaddeb4bfac531473dabeeb88bf9]) (by decide+kernel)
def stopd8_67:=stops 32 [0x1f9b7859a209a1c7aff00bd8a7b2930375833e819008a9800b36f14f4a481ba9fd833f2bf1272c80f8ec01eedff2152cdeecd5027f127434b21547e1268912ccd1c2fefeea97f007bfafcff]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 224 1481 [0x53d96fcad394ef660686de1ad939b803839b6a2fdaba36fcd4dbe3536f4f5b6f27ec3627e02848e8cdbc0c0d354ff0aaba6dd89fe0e2cdabbc197c107e08be0aacd183018431b6e1b74595466dc9e9b64629bb04536aeddde9bf35b565191bbd1895cf36e00fac2980e1aa9b6e7ade0e016f61f1ac6c1c0090f3c5ea7b78d155,0x6e806e782ab6db56fab42d3b5d7c6df0e151eae9b7a38dbb0db33dccdce0dce0dc81d9fcfd9b9c1b9c1b9a1b8e3939b9a1b8c073714ce6e606e586e506e480f9a33720371c37183714704b0d39eadfe7870669a08380b33c6e206e186408e9b841b827b983f3a6e00efb2bd814247e66818ef37feb769fe6db19e]) (by decide+kernel)
def stopd8_68:=stops 32 [0x14867d02fa831e81fe859a811bf43fa4538c8cfd5c502344dee114108450e353fe46386eec1536f1655fdfef522b6afef7e417f0c97d236fc8a00e1bbbfd845fc523fe8e40ff]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 262 3537 [0x5bfd6cfb14da7dabb9160bf802618c07409d85f8a2eabefc40ed77b75a9126f93b8b524ee277c2a7e9682023c4888a9272080874952b17922e92200b962befc9dce83e75fbffbb274298f6a51782f80047050160209f3ba97c2b9004702f80d6f57c28905c50168229f3a14483fd0a91126a1c1cd3585121ac5e1fe870b54c5e,0x3fb6ed158a6dc3018474fff2aef76d6db27f887649f2a9f209f048a7c17fc22eb8a3adb4fe7c1118ba413da52336120fad843a38517ca52e14ffd4ff715b28974dae17dd5b78ff17002cf1be57d9d04ee2a6e7c4dff9dcfe62e60a81801fe0481e3597a2cf70b54de0938175f69c8f27ceaa2e12715f9b6c9ff271770016009a,2]) (by decide+kernel)
def stopd8_69:=stops 32 [0x5b5527f7800833f7419afaa6de11400637f7800531b0e2cbf400b0a59d8fe29f9177b39166e1a5495ff223fbb845491902216ba208a021655214f4000dd45b90a41baff]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 192 2831 [0xe191e0337c837c6fb06fa813c8e37d0cf3238342790df30df239f9ceb4b29be213757ebaf013495d5f687991259d637c037b8b4737bc8e1e3fbb1d87f3554e9ebfc6f700bc89fa988c02f24737b0c56ad6f07ac702c03118b4712987705564e6f686f610cc882de9a62791d3f53738347f3208088737002c48373432082320c2,0x1e1fcd8e6e2064606d34db6f00160337f837f03248c66fb06f8dc30c8b0da89276f6300a837f437ec3244166fa86fb3c7f77a39a3f37f805e437f434dfa0df8139be827f826fe06fd99e6a79bf21bee67cffc6e106c735bc9f0f8037e837e43240166f986f8dc10c8a0daa9b7859bf01be]) (by decide+kernel)
def stopd8_70:=stops 32 [0x1e0020cfdd065befaf00919fba08c24bfc00a6361d197e801ef470007ea02ce3239e9fed243f75551fdced227f68e3fa47394fdc045a28007374b43168201a2592cfc39164b3d7f]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 220 3567 [0xb56bbfc6704070396769fb7d7280c077e0e68708070791fb5ab19c0c1c0a5a5383838343830382c38283824b4d6eeabd9c101c0e1c0c1c0a4a9fafb404d37f97afb1eadb5eb1a70f002c019095d6da8ce041c8ece46ff8427019e0ca7019e461942ed5d3f64f2f184e020e0102695abce00026ff88c04d0c4ac2e002caff07c7,0x5fc385c3850f767577e706070596978e59c36633858384c4f67d4a138286369cee5c0570e1a0e192c2a4e43503bc5a158c27049eb4e19088ab66bb9af27da38ad41c307bb53d894ced5fece170e162c4ab528e120e102becc7527b6bf19c2a7b3850384cb62887ab1293bb173844383caf4f63d59db70f9c0ae4384838442fbb,0x1b5d2e70a89ebecdac6707070696b5c02618e5b301300]) (by decide+kernel)
def stopd8_71:=stops 32 [0x37e3ebee000b743c00118f000c5fedbf0e5fa00d556fb513fda78fa009350166e7a8d3a1a645fdfdc025a6a5a5afea8f70b324d47f7dde048c0ff47e91832fa1191d047f1654ff546473f7f]
set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 168 3435 [0x3800490e372c71b11f5f738cc38b438705738d438d038ccd65e99338c8d4e311db8993718de718071787170638b457dabd49cd6d5daba5b5c71607158638a838a438a0389cd4e260e251c0ab87120711871107108e3880bd6ac70f870f070e8df71331c382a4dc4dda8650db2f1ca9c04f247a76ceb40c0254e52b7feb40902d,0x18ce3e0e3a0e3709ea2cdd00d7214ca8d28c4dc71007200e87538fc38f838e438d871331c6a3aa9b9e29b471709ce1f0e1e07e3fa79c401c7a2bd471e11ec3f38ec1fce3a2c71c9ac738d0f7d404927e70e803217ad37fdc0530e]) (by decide+kernel)
def stopd8_72:=stops 32 [0x11810e8491e0018dfde0014c10d1c9f51fd3fc21cddc42d026cbf9056e0037e3eaed05b90230637714c1cdd4225841978639e03f643eced05b9023062ef0039b6bc00419f86fcdf]
set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 324 3617 [0x7e14f1e393c38a839444fb1ca01c9e64053029d0e4f27e7149a9c9c053a7805f0e4d3c47261e2391cb5396723169729c8a5a9abdad267258725072487240723872307228e3910390c267209634b69373ba9c641c881c845a3bad1fec72111dd38c4390c390875a721002496f73904b5a718052e0ce3f0e3b0e382dd719338bc2,0x676b739a439a0f1cce1ccc5bd9739948fe3f6c2e2ce6403dbfa731873116ce613d9cc06b4f5ee3621a010b9e54d6f759cbe1cbc1b066007e35a19cba1cb81cb607b7cc1980e5a35dbd12e43954f1c58633950f1c560b02f871cb21cb01cae1cac1caa1ca838e520e5000be0e4d0c7261ee605f0671c541ca63aa9ca41c9e64bc,0x40582ef025d06c06d0e76151680f53dbd677373772844f10140ffc58cce3eefece3791609cb6183c7ce751dce7400670e6e3c48d040496373f70864017cb7b6e0619ee76a55b81861cc00b9e1cb47a25496e0618ae3c79eb739cc39c8b5b9ce21ce06339bc39b8030cb0b9c09501b030c57f5b9cda1cd803be6b39ac077c39a8,0x1cf41cf200ce1cf01cde7891b080d23827c17dbd0e4061666eea8731cee7a0369ad9aa03386c06d0d666]) (by decide+kernel)
def stopd8_73:=stops 32 [0xcd7424d4fed00918a93ee453fd403863bf582f500a9b6bc0011810e8491d0c623fb09d5bea9eb6d84dd442d815ac09b3001c45a7df426c3f8008963c00419fbc00196f8e08ff]
set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 474 1291 [0x62335ab9cf447edede90240c444c46fc25398c397cefd5ce790e750e710811254fdbd20401884a88b1bec573988397867dfca73c073a073804078af6f45aa5348068051c85091e244820381ffcb0d0c0c400bbe646824e650a3800673c9e5e37b073211ce6102272e872e1ea7b33019c07ced6ce7e0e7d0e7c0e7b13c7186c2,0xcce8f2c05e16feeb3a383a343a303a2c3a280f6ef4a39803a1ccfa80600d9d125e9430d061818f2a2fe96f45d5ce7b0e880396ac0b9e0b9c1d0e0ba60ba4731504b5bd6743074286f73ab8f8ba6dec7420741874101edee7472d1e9cfe0bab9d021d00072d54c49c6939fcba9bc9e65a55addbd66f17ee76f63e2d5e7e9bc623,0xb9e32d432642d64b6b6604a06fb9ee665a864c85ad075096347c0940a113c40503ff0748163a283a0835c439d4047ce9f0e9e0e9d0e9c0e9b00940e9a3c65a16862e04a0033874d004e065a004a074c87371e24682024b7a2e53a608fe3f55c5e53a5c0f6f6365ac074b03c79ed674a874a1694e930e92218b81781d221d206b,0x580193458e810e7d061a0eb20e7b0eb100d00eb00eaf0eae0ead0eac0e9a0cb700670eab0e6f3c48d840696f618b80ce01281d347ac04e065b9efe3402d1e32d8b47ff1af1018583e7d5aceaa19f80940ea90ea82dacea7006d0ea619d8e0f03db1a01b4019c36036875287521e202cb1d107a74007518751004a0719802d06f,0x15c5e7f3ad83a8cf67d475f929a59d9e3af83af4b6301803af00180efcebb059d5858e9b0eba15e5171675a875101f63ae43ae0b00ac1d6e5a980ac1d6c1d6a58e340e1000d02f9a37e0351832682b003a6003403a5c019c2848f1224101c0ffe1d22586860e8c0e8b0e7b0e840e830e810eb400d0199d6600ce1a8c7b99bf01,0x1d860b3b083b043b00015800f4efceae0e9d05f19701ce058059005615c80f2de8bf16b84b018094060003d15cebb0580c01d5a78e9c0b5b25ca2c03d]) (by decide+kernel)
def stopd8_74:=stops 32 [0x827e195f088317f143b29f5efc9dd7f14d57d20d08757f3c34fc6f4025f205f886864be3f24012050108434627f0934489911c2085a04da0a5afaf00044b1ef5efafbd0041be861cdd]
set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 370 3717 [0x7e9bcece0ece3580ee1d9a1bec0e6876616e2fd3fd808b359d8601161d621d4079ccab01165bdbd022c01dc018001dc6676587651eb00ee10241d2a4a7470403000e68764929d8400c04b601dc3ac03a7c0ff399403b87640513290225bd0180efc59d5e1d3c4b8cd9d8e1d8c333b143b10f5805900560590201d282b9d1a133,0xedd0edb2980b25b9dbc055a1dba4b17cccfe358ea6dc2ad13e7af17ccf58edc0edb3d6f75fe8f3c9b6fe76d076c810d9eb0be627d421b0eab0bced80ed73d609dac17f3e76a86feb17ced43dcdce9933cb3f8b07343b4c941cd0ed20df6f58b579fb0cece01cd0ed1359da01d9e1bc5f95e76f4ece35dbd66f17ee76f63e2d5e,0xbb83bb4d677600529e969e38677587751e72680a50ee90ee835d8ee70ee63d6f75fe3479dca6bb00be6b3b900ac43b8c00f4effd2da15895e28609cce550a1807f395415887711aec5e76f95f6302365b9db41dac7811b0da6c77087701602d4b7a66c629db21daa780b50e26c02a07701acede0edc13f2cec81d80981dbe1bc,0xeec35ec7738772003b8ae7798026005a82cee60ee3005619ea5e0c25b2c66677907779bf9dd604b67938a1800ce1da81de85bd63bc40c7ceea1dfd63b6002500f6e09f9e3bc0b73ba004fc3b943b883e9b01da1de65bd7d80ed2dc677907789e72280ed0ef035a7ededa77791fb633]) (by decide+kernel)
def stopd8_75:=stops 32 [0x7de8020df5d066ba126c7f6a46fb91401c3757be8060dd5e0008c0874248e8637d78db432d400205bebc00419fbc0019afbc0011810e8491b0c14c0cb200102ff]
set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 572 1213 [0xeba39dcf2a9c5a13d37f16bc03f123a12261e1214497cdc38f2078ef60203e99fdcbe78406e78391ec737048e078305521ea4af00be273bd401f43c143c103c0c3c08c678087800739873686f603f0ef5939dfe1dfc1dfa1df86335bdff42cefb05a1007d33fb9d8efa0ef90ef80ef705a10ef60ef53396ba5ff473907360112,0x79021e4ca6781877e98c0590f0d0f072d9ce012440bc612bfac781077e1e24842450178822f018c4f1e44f473c044e77c877b85e0ed9e221e200b9e1e1e0a1600fc6c639e1c00c61e1a58e6f09200067380af179e001df06731e180b9c00fc123e795066f19b80b22b9cf0b2c73b1efd940dd835639bfb28c785048f02f0846f,0x791879119cc5b016f05d1449749e421e401a49b4e7f03b1e3e5bc174739873687890789078f078e878e078d86b7c1685cf05ce0f1a0f1505d405d133f81d8f190f180f170f160f150f140f133396be60b4739073607890789049282f3058c7943c782877f8ec05c299e1c1e103b39c4f12487a2f2858e5f27cf040efe3d248c1,0x78cc03dcb630b622cec06a0df93c0ccc00b640f372c5f01a82474244c3cacf1e461e281a48ba867f73cd82f9e6a1e681e661e641e6200d41e6078cbf2c0dd80d400c61e6018cbf2c035004a0737048e1e017c3c883c4c36917443cbc3cb83cb4b73cb03cac2d84cbe878f3d6e7950794905d1e501e4e4bc67930792879207900,0xa9078dfa2c2e7878785127a211cf430bcf420f410f400f3f0f3e0f300cc22c0318033873784901e2f3c943c5c76035079816319847a2e705d34b5580583c660962fd2d448f8ae782ab5cf3d3c0350752879e16fc6b5cf3b1dfe3479d00ec70881ea357e340319eb1bfc68ea90f39091e3ca9e401e2a7a5f3ce001a8b00b01bf2,0x3305f19865a99ce000ac00b212447ac793878d9e2d9800f4966776e89d533d30076f2cf3f3c79905b2801e8ec1a2754f1833d1c3ce0f41547a70ecdc76efedcf4d13f6e55d1e98033cf8b1e621e96633d283d24b1e9078f472d1ce120be6aa018c37e8f1a9058063092109140f2c3d1cf260f240f180f160f460bdd9e8a00c61,0x3d44b777601703d083cd40ff19885805c00770e7109243c9f3ca43c74f6dc05c01cb4f9e821e683befcd9eac1eaa633d503d4cf58056005909230f2e299e501e381ea4033d443d403d3c0164978cf400f]) (by decide+kernel)
def stopd8_76:=stops 32 [0x3fe800ab40a5a7f00112c7bf7bfbefc0106fee8335f09353fbc02462a4ff914ff700e18eff60bdc02a6deff6491b046ff2863776c396a0050e30f9fc52d3e8008963de9014fd]
set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 518 3927 [0x4e10280de25c63fbf127b670e51e59089068932a93db39f3fd7dfdb5676a68f569ce60d58393c4124c00be2b8ba44bfaab09b694e03e86b04b3f9fca8a1f34f9c38a8458259f20fe13d4017cf6383e79c3a7017020164c615c85addbc4b251a7d4a55806000af005c2de580b863cfac02e049289f509f2d4b94bbb70ae424fcb,0x2909c05f339f7b00a64ffde62e907efe6b7b8a3a3dc849bd44f204950036048f36013c0f8eef7352ac4ee9ccc01f93f232fc3e7b104904852c78dcc053029627f90290b2eac02f9b175bb1b1009227f7cfbcd5146c16b09293c40b16f8fa9f35357b2b4796720fe24a02054b0bce3c7d4e9138a35493d16d2593ff4ab13c612,0x3b339c94267891508002c34382f402820c52d52ce3cbde7291f88140792a45b16ad8c05e12a40b82c5ab292168efa462b3e24b0205cb0b014c2dbcd6d77bf00d843f7ee5ecf88ffa8fc67fee51245b706efe56b8a6a3dd249d14446b0036048c8ff68cffc9c8db7c49f1d26e5167839bff13b3fdcff76a4f2849590cdec0532c,0xc510136b40933392850f122c10025868805e905051fa5dc34a73a94e920ff16e25ad714d814787bce1fe29cb250a5ba43fd6b5580931ba5d5e04d16b501266a492f48052555e24b42060b7bec824b27c85364e1fbfdbad280d6726528d20500b251c4b2ced7ad0abf68b700b6a2ccc80a019caf03b3eafca2e24689265359eca,0x1af3e9618bfcb5093eb8681a60c51500ac10345bd1757f9e83945440d16f7d6660c0930bde7fdbfa720e59ec6136dfc0522def9a509a8ff892e006c21fb024c4e992c12b8d1c4b2d557adcac2a8b720b6b2c049855e4d4579d6d561145]) (by decide+kernel)
def stopd8_77:=stops 32 [0x182f708a9b7ba153607eaff08132dddb06db03158246600102b4f9fdefc82fe192fa45de01c3777fb0810e9fc7855f7fd1e35fc6cd7d7bf0e55ff7004be1128f7e417f0c57d22ef24e17b80d0fd]
set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 517 3947 [0xfb01d9f5c5999b545eb3d13186606c0ad56a01a0af2ca401c80360766c04c0fbc198a7dd87dd07dc803d9655e83c383005e0fb8053edcf1b3ebc067d696667db029f6a1f682a2f51e898a3a5809a1f661f64035c3e146ab15bf9ee427a7e81ae1dca6dc4f1809a1f6416941f626fe7b889c531b3ec03ebcb7e828bd606bc0158,0xe0490385bd3f1c09443f18b7a76f67e281f58251005601040fbc004d2bedb0208630faf3db8f53b40820c126254a9fb7a02698d3da0059632b0faf4f6db19f881f861f80033ef8b4bc603a1cdd1eda7a9ea3f083f04629316acae2cfc037ff02ce6b83b6b545ec3d4e0b387df9601343ef80360afb01b0579f7a0780d0780d80,0xf2bb367ec89cdb83f18bb353a7ec09c5cc6cd92641fae079fac03681faa7a7ea1e3dc03f4cb1262103a585ed3df7eb7a1ebf7f4e7e711e02f1e4e7e487e407e291c8fd22c7e887e8013f3c01ec974f1dbd9f9c07d4dd1f9a1f982e4983565716109813f2c084c3f28955c5c5fb3f240fa9ca084c360480ac10385bd17573f200,0xcb0bfc473c2b39fc81fce1fcc04141fca1fa87375f9d5d49e341f99fc80bac0a865bd0210b7b3f8c0f4f4d5580840d8bde7a9cfcf0fbf0fe23c04987e58ccfc71ddbd9b73302100134569d9bb367f087f007ef9eb7b3f78163fd4dd58d9fba0a7ee07ed82f71ec782fe009800e8780a00fca199f8c58fd90dba5fb3f6835b5a4,0xfe9eddfc2d90ff50ff40fd6399afc693a4b9aafb7da9ed855079c49e601cf0e20f98fc1cf3f7a4f3fcc3fc82f0890b2b8b850c73d41ff9ab69c09141801f8358ff10ff002860fef0fd539aafcaae24eea12c44e22c160e7f607f7014d07f69e9df59c198fec050704f63c5fd125e7f5812687f51eefe7f4802f07f4030d9e181,0xf1f034e3c4dcc7e0d389e7f987f905e1121668bad68d8ff807faf8fbfcb97b783885b7f01c84f6ff155f8cff702e20ff62bec7eb9cc57e149925c56]) (by decide+kernel)
def stopd8_78:=stops 32 [0x12b201a9012689132238088d0a9a07ea07aa04ca06da062a091a056a0a5afef00044b1efdefefbf0041bfba0cd7c24d4fef00918a93fe453fdc03850460ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_78:stopL8 stopd8_78:=stopg8 (stoph 711 2753 [0x301fd00b13a0142012474f71a927b7f40204fad8d9a636b7f07844fa9a6860f09bf8fd0070bc05210062c802880208019bfa00447b05820fd3e3a774c62100103d00037f2128f3e0eac0daa63a8bc2c113987ee3188b6fe7ff83f9ffc1ffa587e1f1ceb513bac563070d0fc1a70ac62c6e63f069c3ff04e7fd87fd07fc91cc56,0xbf6fe3f4e66a05bf1a96f003a278bc1d1138fdd699a803860e89bfc74064f2030202e79016101510030ffd01b613e39c2c274050404c334c2df434b772a241b60f3f0ead10121eaa2fdfcff401b613a02227bad334cf6fe80800db08078807080109feaf403434f470eb61d6a7f57a7a01078d4c0b450b3d23da3f8335304f40,0x8148814081380c886fe86a6864e856394d241d204c204a20482046204420421595e6aaabfab0d120c480be00a10098e1fec0154333fd4064401783534f1bfa158e133274b1fde1fda1fd4333f94408002a8407c407840744070405c401001783d9c14cd50f400f0d0eae0e78101b101a3cc6554556c605007b39e02e03354b0,0xfe0ac80c9e2c7f807f70ecfeb0fe6007910103c7ff96dfebd03103d03013fad493bf905403c881791c89a667fb95feb203e6fe80c080287b401e66b07a107870758073c8c5d5435601e4024c3da0aff5809a0cd63d01e440784060f200a5b7f0f3d043abc4f5f6a05c205a20582056201e1ffc5bc71d070b80550123802f0815,0x81d8150802f1eaf40e840e440e08f64e0539ec7fe327cb27029cf0fec34582f905e0539e1fa7327cb1fe2179fce014e6fe81009ccd72c7a18758873d1e62a8bc0a713f80520cd72c0e1814e57efe8081bf9ffe1c76206e206c1bfc1a9c193c1590206a2068206620641575e6a6abeab0d140c4a0be20a12099000f2579a9c78d,0xbd210481047103c23aa26605e14d00eda090208e17853409ee27a08c78ef90ef7020a23849a2bbfa08a17a088049a793e38be62717d02f0934b6143082191d0420dd50d770c240b41020a062704cb21f316802f446681e082191d04210411390341051e4f1510410040fcb207c1cba1cb8207a050c207847d77f0a84b03675e,0xfa09c634e03905ea0ed04f0dd70d790c260b4337ffc94138af0b64b7965217a63b67bfa09c05b2793ec81888180826882611c81a4e6a790ed353c412c4e3ff8d75100a100923a7d8ac901cf0ac92c0f98fc1cf0b3e13cffb0ffa104a2d1cdd60d780c250b4227a7fa45f5050a104913901414309fe8f614304e105081e02cbce,0xac98371ac805080487bf99e6933af4f7b507441ff81b6105337f8f63864af4e82d082c86ce4836c20b0471fa09e036c5a62b882b95e9fe4020d6c9f7f0784066727671c1e113fc82b082a91d05413d905337f1fd3fced7a7414841448fbf8fe0dc6f703faf8f6b77f41380b88f579c301bb01af4184e1688582e21050239015b,0x82f082e88059e37b75a3cebe3c048082e082d8]) (by decide+kernel)
def stopd8_79:=stops 32 [0x33577d3a456ee0d5d4d80726eef001067ed8335f7d7a457ee32337e49fc83370cc16b80a09dc827e19825f1034a084229fc225841978669f9152e7002ca9bc827e18afe46eec152e7002caff]
set_option maxHeartbeats 0 in
theorem stopl8_79:stopL8 stopd8_79:=stopg8 (stoph 260 4108 [0x41944190417c029074ca4d26c4bd131408406252ab44f08eb20c620c2590621060106310620827d9ad1e6152a756d06101081060105f1c622924925a97f614c3a552ad8b93487b5a9ba5da5af776570178a76a64f1da513e2668b490b4825f20bc20b83b2d1cf20ba20b653872e913ff5c76349da5a0be3ad8e19375a47ff8d,0x837883717fa0da181331c8360ad06b01332e3910f24a93d2157f948802661834a9513d212700506a106903edaf41a09776c493ab43f1e3260bf88338ce993165f4494a0fc6af2f4ddf17495af928b4b106625cb2f8e9b81dbdf414c0bb6abc76c7dfbfd068106710660983f395dfe829082881269d51bb63af4194b0b0178419,0x4c000b107925c46c47d20de63efd0791078005710771d31669b49242907610753a9a41c841b841a80680302951a41d02360b77600592c05710732a2e923519551d483698fda0e40bdbd07115dfe1e8380]) (by decide+kernel)
def stopd8_80:=stops 32 [0x30f4de413f0c1268be41978648d3dd078b0695981228007fa6f7800833f6c196fa409365e1e298103fd3f9066e19ab93eb0a05b3a4be4536001a2ddc827e1b225f27d42815bc3450b347f8020e0fb7]
set_option maxHeartbeats 0 in
theorem stopl8_80:stopL8 stopd8_80:=stopg8 (stoph 266 4208 [0x822d2c9c692e901c809df49ddcc5171c05d607d22a6769b1a945dd98497aa07a52aefa2e34f5bdb1f7d0812ddf8098210063b63b63b6301484204420006ec41fc41f841f4b780a47bd29b27bc681bb123a6d293f6c683e16af41ecc74d9a0f85a9bad4d07b21a0f45bce01483490da9d3173690f6fe80164befbb5a6c795163,0x7283bc7bbe9f211a5a9e5dd4fc75d211820ea211621143aea4eaa4e5c892e541d0077926ceca2e40b701749684495e84392e3002c422076049db4afd5e843169b8c17f1085258397a78c1e149dd5e05fc42109668bf171e4ae7684410fc8398e95ab124fff5371a8438843084288420e0baca60401601c83c2832d3e3420cb19,0xeba7c735172c4b95d2d9cba120211e63efd84f8e7a42442e5497280984bd341e4c60261653e3a28b9425807a2120211e20f03a55ab49f1d345c994e5cbf90771d6db49fe847084614e5dc6a11c20ec03b899]) (by decide+kernel)
def stopd8_81:=stops 32 [0x15eabefba11683ce890aafbee9a414b57de0008963cfb77df3e418346d7c3558f9f44d7d505a7a73b5713b605db3830af5afbf7422d83cec4855befdd0c6957c82af001824cfcf]
set_option maxHeartbeats 0 in
theorem stopl8_81:stopL8 stopd8_81:=stopg8 (stoph 457 2968 [0x4c3c280ac0098215877e05a8ae2d0230f9405f405905a156215421522150214e214c214a214821464b0158c6811080d07ee07da87c987c5885108508299b2100dc2140213e00b2212c213c213a534270426c42684264c684c10d0210fdb0fb40f9210970909615c580b202865a9a12a21282126212478a5efbbf1007a00984b,0x17e4bf63b00e82050204e1f341f32056c1217c217a1ea61d8821420a84b8af8d0bc0183221f6e47856c100bc01705a98a2d0bb10ba10b910b810b710b6005925e34098406c3f743ed83e5c3e3014cda0a9a16a00ac212c216821667a859085898c05910250f96109615c580ac00e67bd42c042bcc685712a0481f2a0a42d0ad0,0x6608658299b6100d61eaa1e9e1d8c1d80216c215c214a214621302b8b0130970304978d02b0fdf0fb90f9c10c5017f10ca2990b4290f12b80bc53b0b01784324c602f07ef07dc07cc0862042d0a200a0298a86400d0c710c610c525e340a840a43e6c8f431023d503b1457060bf80261e01ecb21860b43081404c10c110c001a,0x39602612c0542c80f87c801e2f8cdd0f510ec210b810a8003d31dbdefc04c2c0c054101e0f8f03e5db1f7f8e5d02e0f9f085a14e03015001300648a7e150d010cf00a7102d101d0fe10fbb0f9e0f8e05337020f3d583d403b1c3b0442dc4298571602a0026002a00608867086680260816080e07f007dd07ce87c68863085e08,0xe710e610e50ddd0d820c2a2ca405910dc10e410e329a1c421c221c021be21bc21ba21b80b050c436ca686d086c886c086b92c05411e305fc4358435443506686408601eb5342ec42ac1602a00260060881007c882f8cde0f520ec32c85d08550ae2c054004c004c005410d310d210c710bf3d69685c885498d9809802fe21a26,0x43f80ad802e043f4a603d887e087d802c8cd0fa10f90dde0d830c2b2c2405610dc10f810f729a1ec21ea21b83301cc43d0a687988790878887814d0ef004c1980ac009821dc0ba602c88768876087588750874802b0cd0e810]) (by decide+kernel)
def stopd8_82:=stops 32 [0x63d03f509e5033512250c45121d09d4bf204f28d066a7f35165e59ecdc3f584f2c0cd6244b0c45890ea004eaa202968fc33480188a7f1a357c3551e7d122a0a273a09da05da700cdf]
set_option maxHeartbeats 0 in
theorem stopl8_82:stopL8 stopd8_82:=stopg8 (stoph 374 4317 [0xfe22325343a804c02688c088b84ec88b088a8887887414c0741114111311121111111029fb443c440c163cb5029a1f421ce02fe221c0098221a036603a08819e01ecb0b4d10c110b110a11091980982210220e220c3344144410440c01ecf00e853b00e833440c0ad814c2c0b4f29a2042202220021fe21f221e021cc21ca133,0xb7b1b44880150b57a242224057a23e009a011c6c66a65fb1d9583885a56d15d49f527ffe808e0c88f0c3d42b46d5c5cafa0e1f64fbb4450a6876802a0cd11d111c004c111311052fead668c2e0b5229a1f821d833015001300130015044484440441043f8446c4468bfeb5aa30b42d44a687d88788875887484cc04c19a22202,0xddb1f7d12825f7f3ee921a4e2abcba731da1568d5a1f7105604f2f1ab4d693d7ffb4c2d42746c1583cafbf636893991b57811c009a4bf4d4e3b57abb4a7a2a2936a4de835a3fea02384498449461aa14a372f4ca9a4eaadc653406ca623d6d7a248631655527741e9fb3b0150448cefdd8394aba4f29dfb8e5c595949ed5b8ed,0x1c8f2bb07bb44e444e0023801c8af002cf5bc04d2aa6d6ab66039003417dd6b141e047089b889b089a889a089888978ee594c622665b5e89908988ec05411301dca89792edd12e2daf44b4af013456ec04d2bcbe4008e112c112b19809a55480167a5ecafda701c80fb404d0a45008e0c8951ad1291db8068021f8fc5d412f7d,0xd6d2d7da04700ac00058afdd780e427d5e9db3056002380]) (by decide+kernel)
def stopd8_83:=stops 32 [0x5944ad0126891322302d4e7e8d3a2a124b5343b94ff918c153771652d4256bfb422eaf940ade91a2968d0f98a5afed0d6a13d8a5a7d11757c7cd7f7fd1ad3fc013da7d35141f122059ebf]
set_option maxHeartbeats 0 in
theorem stopl8_83:stopL8 stopd8_83:=stopg8 (stoph 208 4410 [0xd6d7e3f5814e1dd79029c593945626ff6b17ee7637a34902f05b32a149034467580981c4d8a581446340a991af19ca3c553855b32d7e54fadbf829c57f8c67215e9fc67200a70f0d4df56953e6939936018057b00c02034c8578ce301782dc06013f6f45d5d02a0e9fb7a6d39d36e81d3235eb034400ac5aeaf2f6b697d56af2,0xff36572b760268ac0c033f329aeedb7d1959329ecb629459f934090253414d2d0240572812067c7a561570e516946af3a157062f4d089a28f85f505cf66af128df2b2601e99c9b2e06006b7e6930130297f59de654892611189456259fb5794563bf829c7a]) (by decide+kernel)
def stopd8_84:=stops 32 [0xd1a9a124315470d44cf470b2a020696aa02069408450206940c951817f0d14ee91c337e494102dcbb881b282a605bb04de206941527f0932fc59582dedba3fa43514fd22c1817fc8a12b60a8ff7]
set_option maxHeartbeats 0 in
theorem stopl8_84:stopL8 stopd8_84:=stopg8 (stoph 168 4439 [0xb7affc570aecb8bb32501c8706a371767ffa7402901117efda03884acfff52ade4eff08a472014f124958b449a4a26db899114bba99c4fcf128916c117453feac31749b9dd4ce279b37e6f1ff11cf29ecb67ed1bc61805d505d48e14bff0d8e50c57f31a8db95de3fc0802daf08901207ade4ec600fc22ffc357e69300f4ce4d,0x5ae7799451b5db1866176a39c56f023c22ed00f232db4b75585cdb288bec138808f2db88513f87046d95b7007e00a25b]) (by decide+kernel)
def stopd8_85:=stops 32 [0x9073d57b83b74fe3e2913f6db0fe3e26bd23867e39e83e26ae8557709fd217fc9c3d1a22f448f447d4b5746c52fe9392bf7045e81cf41f1e49fc3fd0a056f0d14fe91c32fe4c13f9e2e44382cf4fcefc322382a0e82ff]
set_option maxHeartbeats 0 in
theorem stopl8_85:stopL8 stopd8_85:=stopg8 (stoph 187 4460 [0x8cc41863cac5d8b7fbed79d06185406101862c6f1790faf628a470186151720184061872b0809a105c2163f0c5585c2188d9790baf528265652308654b84522875050da18f9585dc8404d2ff0f0e50aa2f5fe60f021c0148209465c23dfc8404d2ff0f08c4a36dabc2492db007e3acec2491c6809e05d5f9009a3a10e8bfcb85,0x25f23df779d0874013ce8fc40573dada9cbb8239adeefda41288557b35fd5843a045580aa009e578bdbfcad11a015474bc10f88f7a20940944a913a46ab20e381f6a8380095838e111b23b08f819f38da0f8]) (by decide+kernel)
def stopd8_86:=stops 32 [0xb6316c2034a9803fd1a747c89fc9f452d3788babe3e6bf8d6e45f6d7c7f2812cf4de77e96bb910296492e59e8d1659068b78a32165a052c8344b3d2d6c5ac87f17d5246dc63d034acc09181fe4e09f53f3b77f]
set_option maxHeartbeats 0 in
theorem stopl8_86:stopL8 stopd8_86:=stopg8 (stoph 103 3001 [0xced41f6107c118629cbea70009ce000d3fd18625cd36a4013c36a40d7d30874f67011e099c561d780f857f907d0e010da8118511840e0002029003e06d38136a4d507b29843a04e002980a45784da925ebc6ecde8c01dfb7bf2e8bf8ed6541d8afb43800283a92e84488c188438145f841d045f4d7c7ae1200e35804f09d0900,0x1dca1538ed45a8de81f62]) (by decide+kernel)
def stopd8_87:=stops 28 [0x16de3f88babe3e6bf8d6849afb6da09161268dce2dac5b487121e0a37980bea0c78d2a122aca342828ab6841a869296ce96ca3ff013fb3f6c282c20d48c17d418fc0ff]
set_option maxHeartbeats 0 in
theorem stopl8_87:stopL8 stopd8_87:=stopg8 (stoph 224 3056 [0xb218b0231223103b465c4658465446500bb096b1d4072119300552c8c988c788c7169a17601f464846444640f657409e118f118e1082005527e4174b287d18d118c11ca1f95c1b508b0d462cb04bc4a02a92e135dab013c3508a118a11872d0ba5e5ab24e6bb462c4628714a0390e0a31223103b421c4e0390eb230e040720a5,0xd7d9c03106f466cc76d78dd9bc09009bbd63fcdab0d26048165606007fa31223104a9e6d509e5359db80c01bf723343b0184b4ffaf74b2f675b64e030884686a3345832823a22c4007e6a699ce5811d3d94055011d3ceb023a6a02a88cc88cc16464c4584420c34ce60a504749603908c98e0ba04008cc88cc09f280e4010018,0x1c4edb751fdb3fba573b4570561199edc674167611993f]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++(stopd8_3++stopd8_4)))++((stopd8_5++(stopd8_6++stopd8_7))++(stopd8_8++(stopd8_9++stopd8_10))))++(((stopd8_11++stopd8_12)++(stopd8_13++(stopd8_14++stopd8_15)))++((stopd8_16++(stopd8_17++stopd8_18))++(stopd8_19++(stopd8_20++stopd8_21)))))++((((stopd8_22++stopd8_23)++(stopd8_24++(stopd8_25++stopd8_26)))++((stopd8_27++(stopd8_28++stopd8_29))++(stopd8_30++(stopd8_31++stopd8_32))))++(((stopd8_33++stopd8_34)++(stopd8_35++(stopd8_36++stopd8_37)))++((stopd8_38++(stopd8_39++stopd8_40))++(stopd8_41++(stopd8_42++stopd8_43))))))++(((((stopd8_44++stopd8_45)++(stopd8_46++(stopd8_47++stopd8_48)))++((stopd8_49++(stopd8_50++stopd8_51))++(stopd8_52++(stopd8_53++stopd8_54))))++(((stopd8_55++stopd8_56)++(stopd8_57++(stopd8_58++stopd8_59)))++((stopd8_60++(stopd8_61++stopd8_62))++(stopd8_63++(stopd8_64++stopd8_65)))))++((((stopd8_66++stopd8_67)++(stopd8_68++(stopd8_69++stopd8_70)))++((stopd8_71++(stopd8_72++stopd8_73))++(stopd8_74++(stopd8_75++stopd8_76))))++(((stopd8_77++stopd8_78)++(stopd8_79++(stopd8_80++stopd8_81)))++((stopd8_82++(stopd8_83++stopd8_84))++(stopd8_85++(stopd8_86++stopd8_87)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 (LA stopl8_3 stopl8_4))) (LA (LA stopl8_5 (LA stopl8_6 stopl8_7)) (LA stopl8_8 (LA stopl8_9 stopl8_10)))) (LA (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 (LA stopl8_14 stopl8_15))) (LA (LA stopl8_16 (LA stopl8_17 stopl8_18)) (LA stopl8_19 (LA stopl8_20 stopl8_21))))) (LA (LA (LA (LA stopl8_22 stopl8_23) (LA stopl8_24 (LA stopl8_25 stopl8_26))) (LA (LA stopl8_27 (LA stopl8_28 stopl8_29)) (LA stopl8_30 (LA stopl8_31 stopl8_32)))) (LA (LA (LA stopl8_33 stopl8_34) (LA stopl8_35 (LA stopl8_36 stopl8_37))) (LA (LA stopl8_38 (LA stopl8_39 stopl8_40)) (LA stopl8_41 (LA stopl8_42 stopl8_43)))))) (LA (LA (LA (LA (LA stopl8_44 stopl8_45) (LA stopl8_46 (LA stopl8_47 stopl8_48))) (LA (LA stopl8_49 (LA stopl8_50 stopl8_51)) (LA stopl8_52 (LA stopl8_53 stopl8_54)))) (LA (LA (LA stopl8_55 stopl8_56) (LA stopl8_57 (LA stopl8_58 stopl8_59))) (LA (LA stopl8_60 (LA stopl8_61 stopl8_62)) (LA stopl8_63 (LA stopl8_64 stopl8_65))))) (LA (LA (LA (LA stopl8_66 stopl8_67) (LA stopl8_68 (LA stopl8_69 stopl8_70))) (LA (LA stopl8_71 (LA stopl8_72 stopl8_73)) (LA stopl8_74 (LA stopl8_75 stopl8_76)))) (LA (LA (LA stopl8_77 stopl8_78) (LA stopl8_79 (LA stopl8_80 stopl8_81))) (LA (LA stopl8_82 (LA stopl8_83 stopl8_84)) (LA stopl8_85 (LA stopl8_86 stopl8_87)))))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 1092 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 32 [0x108e9132023080934489911c2304548013f216410851012fe13e9710c445f5c8847e96ee1a2f78896ea1c882a296e61a1578896e23fc450fd]
set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 325 1092 [0x2ce61a388f44d6d2a8242c91ebeb21648f5f39f2d70e4312d6be60e25a3105ffd6676c4ca55c836ad7b99bf41ad7476ad1883aed4adc2ba5a0da945f13791b9fff64368d6b77924ba62552137a3711b21d769643c251371057f2c8b20e595631bd1b8b2ba0eb972badfab98acaeb2e8794795fec1c96b58bce428dc412466fd7,0x95df6b8bac865eb69c1942c53aff15388328bf9344162917092fd525926c6eb28824ecf369e6a52ef494f5544120967328be4e24b9924954a74094294694a9e82b5cb59464a54d5550edebf9eace5c25ea4825ee6e589609709b3c49ba9a809337cb5eb8b8495a5ba4839ce448c59e6ef4797790a56a73ca0913499490739cf3,0x76fa222932a1fdbabf9af4eb3e2713bcb69a076d5ddab69ac85df93164394790fbf94ac835483efe46b3e1d729459e328]) (by decide+kernel)
def stopd9_1:=stops 32 [0x8c85910208474851132024ccbfc850be92482470d08da842010d09ba8455f0d061a8416b0d063a8455d060800c205e80a501d606fc0b11840ff]
set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 462 1208 [0x1cdb9bad79ce5cc39cebcf3d64dc5e5d6c79f24919c12ce419be7a209cb47d5171adfe5aca948495529fcabe2ace64e75f16a98944f8fa53273af8a52c48ced7a9d07daf9cdad5d1329409307dfa75ad5ae7178fc49a51275f01a276b0b8b5ca2d1e8924a1487b3a264ecc73e9e61316934e7795bf3b20d4ea011c46ef36435f,0xd7d66f2462c8256eb9bdc462d7d662cee8b390ebe6d5accece72861d72d6892e13ea56bf73cc32d7237fa1462e76b5e75f9b448926f6b17f32b5f986beecfb39f1ab5d7d2a4262ce50c9dac925426bf9866f711b20719af2e2d7696721d7279ce5cc83af9d7d551bc5cd6d79e7631bdc5d3d1b5ebcf4b59766dae5e86b39d786,0x9d85ae405e8a52bd2ed3e80974d4d24d74e14e74ed4bbc2590cb4df491945909b990240234b54dc4ebd7ca3449529689cee93686647cc81200329673ccb39c8412035cb591aa21d882401449849b4a64a94ac496b901bc354b94ca4da724c1e648c92522485a2ca3269489d72d2631688242cadb168b25ce13acccdbba16412,0x5eca975ca2522426204ecd6e929b49dc907af5dd9afa3f3aca71a76a73f94f3afc0f5ad18276157ca8a20964aa48c59989948413b35cb593bd1a42992]) (by decide+kernel)
def stopd9_2:=stops 32 [0x5d517d2c70ac21ca84068a7a1a1a1a896f21ca83228d0589ff5020d3eb04008590420290bf87097c75c0ea821902620126891322384608a90027e50ff]
set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 415 1368 [0x1b9ff07e091b5ead72c875c9b882bf93d77672bf877aad795dcff912ed612975ebcb4b8b5ca2ecf5c84a2d61217d64bd2e130d36301b604b5938ba50279b74bbc41d180db025acb596732c3172ca94904b22553ccea51256256a40db35cb59344a374e130eddda40db339e09f292d65ee6eb49c49e09b784980ec115a090beb2,0x64f5eb9b9a623a269023c7204f30938b207219a76e0cdef3114ea8398980e433a93dad77edea2072193692097154f8ba4e240ec0205c8e9881181849d498828cd1144ca8346ef03b87fe2204299f44289de2c93690bbf20d5246603445fd6203299fb8904a314412ce739367eca75c14933c451882ffbb87ad7d8ab5c9e26cf9,0xf5937104b26f96b5f3f968ddf096b3389256a726d608a9ac98bf73316bd72608a812ce41153593777fc6d608a846521f64c08a83101582cebb7689e4eb75bac50249b81ab025936b46e25ff5983ac98b5799b26d3ac98bcabcc10d0ca4b39cebc821a1672e20ac57f42e89aba2ce505a043436bd79f63e4c5abcf593c842259e,0x19d7ce4996736fc9b47ab8bb5d1243af3c]) (by decide+kernel)
def stopd9_3:=stops 32 [0xb7b023e7f0df1fb42f950832d060bfaa47f7008591020825ce902fc1ac826404b90126891322304009190b2204108e9132025feb21ea8fd]
set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 596 1476 [0xf39de75d1c4aa104284a91800f717cc0e617fc17f8056c17800613a970bfa5b1f17f05438be40bd00bb40ba80b9004f24d0ed262fd82fd0af3b0be40bf20bf04317dc17d8e62fa82f910ed17d0545f305f205e705d9098ba60b8e0be20be00524a17bc17b82cc6b58bda0bd80bd66b17a817a4e62f402f38617983796b80ac6b,0x8c240c0e3b1f056c17bc17a84891788af8bb80bb073056cf3abe7551b4aa104e448982e8611358c204fe2e0ad80a5030382fd83079ac60e060d15e630601888c160c140c123a6f02940c0e02b60c100bec19d1705281630383001cd57414a0c3031ac60505ee05e912a45e105db03e2eb80a50302030183010593e40930c0273,0x4629062806270206703131670b965a1a8cffac5cd1c2e0ba1894945de05ca1c3121ac3710e475c5ed0e3b1188c188836b1884d6310030f830f030e830e02e2e1da30d830d02fd82fb030c830c0ef317d4d630b82f602f582ee84c61606151deb748f475994dbf108c240bf80be847178c0613491850052870c2602b60bcfe2bb,0xc3ee6e7191c7186462d5f178019141910190c19081904190018fc18f818c818c418a418a0d7060c18f418f018ec18e876b051c36b8c720c700c4e386370c09208f5c231b031a8096831a031986b00861bea68c640c6204c021809680c63001470231796033818b80765fc62d3de316006703158315006f009206b7bc0ce353,0x954190409b1c5e3065c1c32d96778cb40465906583ce011c04400632b832b15f04e4371954192cd418c8057c36f52f8bc4333432a002380880ef192c194c1948af87d6d6be1f03d80632595fd5ff1944194018f0193c1938f383e07b1630c9a0c986a08501f03d8192c19200631f81d6d81ec0bc23bdc32519f1924e6324031f,0x233c0e18cc18a8e1eb5c5e40677008f067606750645063901aa1d6e33a03398339033883380e02c8195c1934063221b2d5b8cde0cdc1866d066c0086066b1c3351619a419581930190c020419a0b7199c1998b77c6652dc664008100a50c04303319e198871adc081066106603506321031c0040832f96b770cbc01180cba731,0x1c34508f58d1203860d1039d8d0e0d0c0d0a0d086b070c19dc19c419b41994197819641944192818d818b4303326b8d060d040d020d000cfe0cec0ce00cd80cc80cfc0cba0cb00ca00c920cfa0cf80cf60cf40c6a0c58180ff05e535fbda19d4198cf0318d018acd7ef6b583541863c067903ae331060218e1e8]) (by decide+kernel)
def stopd9_4:=stops 32 [0xb2204108e9132025fcf325f5f78429fdf7bc034e2c0049a244c88c10024642c8810423a44c8097f64106bea498491047a076412b871d7f]
set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 501 1675 [0xe36b2e7e73bdb1a389b6105284068bdcd0e62b02722c4184da7599cac1622d1f77d4d058834b0c1623996b306d0dd829817335a1bb0530d4d0530d606f01b6be724f625d5051a16b0a34179b7eb3780161adaf3cec637b8b5c25ac2421c120908f6b378bf73b18b5c8de606a80900ac6b2d6ec1f4083e07d0b188dee0218096b,0xb17b6b36be7599c09a9ac81350acee9d859a1bb04d4cebcc13535814a3adedae1bb3075844d8f9135810a35830a24eb3381391dc9236f58fe4507a20917011c24904e4f73757db7a4490e1056c41eaf2a2d653f8b82720214146c6e75f2f18b5d7e9fc5c10a0584413927f170428b1b517042816451d62281d6443fd1e608505,0xd9a284d1641914495ccc7de4c924da51a5724faa20b87459ce41966e24b30f214187d2813acb5cb26289c72e037cd7ce726037c06acef849c06f9ae51198e739301905c75f20641ae4dddfcf8dae0640449212cf8b26032018e75f3ae8dc465fc3af9ceb836a1672e20a457f61a8b396068c0da9aeee7f36b177d51164eb9b5b,0xb13294098fe52e989e61c29cbbdc40d280239937298837552fa34f44834a354ba3a7c0ad81b89ba68804701a51df11269233b90fb35f067038d7c3e291149b21f06702488355dc984e9487c19c33292a12e749f0294067a5de5ef91ce6cd7f2a5c279866a5c59573c448a4d251a55a5b2432d202184f2a]) (by decide+kernel)
def stopd9_5:=stops 32 [0xe17f60b7aa5fdfbc02464408210a2264049997fe8797d30903927f7eeefefee7af2fefddbfdfde11e470f06ca35b0ff3cd93eb05fd523fb8064ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 659 1724 [0x3998399011cc41cc4d63980e1cbc1cb8378e5a6bd71bc870d9a0d8415b8e580e563249514389838480c6f100b209b8adc1ab072a07290c3940393839303928389038403920391837800a18391036e8e2b71c841c801c7c1c781c741c701bf01be01c6c1c687418dfc0dee0e320e300dde0ddc5b9326e871706dc1c3661e1b042,0xd661d6070ea00e640eae0eac3abfac11e11b9ff30eaa6baf84754158637286f1d4c1d481d441d401cc4d7a5d0e9e3874e074d15038c1cc470e980e960e940e920e900e8e0e8c0e8a01c60473d1ff826874407430742074107400c39f839f185d0e7a4134e1cf01cec1ce81ce4038c77eb1ce01cdc1cd85618dc81bdc39a839a0,0xe470ef00eee0eec0eea010c0dd00ee85beb70ee60ee40ee20ee00ede0edc010c0eda1bbe3b603b5804303b51513697f0a02181da41da070ece0e8204766076507642c3b190c08606e70056076206e806e72dcd9ad63b083b003ad83af83af10c6e60dee06ac1d601d441cccd63ae83ae003983ad83a7039b03ad03ac8ed71b98,0x380f365a6f70f34187990798023cb9ac79635da1e541e5006acd63c984c6e01c3c783c703c903c883c803c783c716ebb43c683c60e1e2c1e281e2427afdf08f101bc753073507851c3c383c303749ac086075807850784078306e91c3ac03a9039a003983c103c09afac0860780077f077e077d077c076a2a2477b3f0a1de81d,0x3d983d903d8808a10e503bc347b107aa2181de0e5c0f486b8f606b1ebc1ba8362a18f407bc79b0d03bc30f5c0f5a0f580e82587361c3d590c78a078307642c3ac866f2873a15081f00e5c4fed871ea870f520f5002280ec6047391c3d383d303d283d20607381e8cd770f440f420f405a13f0e1dcc30e900758f3e0f3c0f3a0f,0x609a7787c807c72da78f82187660239e03e303e280778e1f105608a03e183e106c7ddd51f041ec436182280e5e0f4a0dd61af41c7a10043079c0d04501e2c1e101d94b0eb419bba1cec542095839790e504501f001efc701de0f621bac7be35c7bd0d0c7bc023a703dd83dd03dc86bac07790c0ef07b807b71c3db03da83da0,0xe3ea1ac7d30730218de00ddc03352b980e60f1c1aa26c3ab03a48ef0f3a0f2c0ef60e7c4a3a401703160fa43b8f965b5418b2be3768a9ab41c18b0795078d077a07690239e9ed2e87d1018b1c3e583e003e80a9bc3e783e70e1f2c1f341edc32a3e600a980c7cb1cadb054c778dd81ad40f982a60f940f920f280f180ef20ed0,0x7b606f20d2ae61188605c801ccd77387b506f10c3b503ab83a5003983f503f49afac7e807e707e607e507e407e31d28fc40fc20fc00fbe0f900f840f680f6400e66b8fbc0fba0dde5b9a743d103cf003983c783c283ad861d501ce002281cc01f701f6c1f681f641f601f5c1f001edc1f581f541f481f3070f8e0f661a0399a,0x1f8c70fda001669743f61ae3cf83b5861fac70474b07c3]) (by decide+kernel)
def stopd9_6:=stops 32 [0x3a428899012665feb365f5dfb7fbe42136c9f98586892db234332d91a2096c8d05cb64227065e0c10074411d0ac605910208474898ba0241ec8ff]
set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 480 2030 [0x11c713936b8b2f8b818a0c48f5f9b44aa4ea63918bc0dc002382e4df212f3ba97fd9a011c06e0050409b3eaf8318017a031407c523643e0c600cb2118fb57418c0bcefe65efb1ce46cf80430181012b0be6e412d73cc69a4043018132135bdabc40f83de09a056cf9da91c7de412d7209a12935117bc920a8251533d7afed24e,0x2e46be73acc0d508c503c83543b5cd9b6b4fe41911486c0d506d60b905936bc83276b9891eb304839433643ac17301e720b99aee2c9893e15399ce720b986d790e590eb689249a4f3d708bcd6e5090bc5c08a9ae4d26d3cc244fba41720b3904e002940454a604519b7c8c52285209c05e288cc48248a4c25024dae0e81ac14,0xe95695fd8261b4481f01b35d3607aeb2b1a6a76fabc9c49081de2ab44e87cb8bc09585121b69d6594497045818d9a7112496739c854e6739c81946beb0328c83d7ca149b390a9c629d61ce75f59bf20fdcf30c8dfae492712952e53acdf9f6b07e766181941bf5fe265216c9d79f3b3681941bf5cc412d60f2ed7b7212268ed1,0x32d12e90e46cf96a5c475165d268989c5e03e0d7aea1203a81de9d659d63e41caa209584d2658a83c39412b3ce03e0a8ea912c52d5217497c904acb1b7cad690e08a0b15430eb2cea103e000f487281f079c59c94412b252cea9103e098ab1463494]) (by decide+kernel)
def stopd9_7:=stops 32 [0x1193f2c8810423a42889901266b88008810422640559088c0678169012a0126891322385fdfbd822a5fdfbc027e48c859102086cff]
set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 556 2088 [0x9e188422c41d04191e702e41154115210e83ba3290c627c83103ac8a808a5089a0893088908830c4539e21c872e484340b8a45311f772294f3ba843457d50e1c99ac21a0c4520ed7ae4388431010d0426842081cbb5eb87c0bf04518622881705f8f11406ae8305f8d7d6ef07cc87008611ff05f8d7d6ef2130210020e40e7ce,0x6022822ec22e8d643b802b8421841d84199af5c8b908b808b708b608b508ae017208ad2522d0f116611381128111811140114116411625b988760865085d08580854008a15fad7f1094107c1883722203987dd6b22c022bcf4a457045682e4560455845404509e226c222cd6181146beb3eebd0c19b990ea10c877c08a35f590,0xff988ce03ae62334d705a4091903ff715119811961194119211905c54e231c2318302d26bcae21a8d70e4c23149486935c8b6086835d3e42284621ac8b508c308c205cc1c9846084339ae62300d69f172254223805c8022822b822b422fc22f821e4219821782164215405c87115c115a114c11446a6f117a117810f03bc4468,0x124728e235423440dc54ef010c317cdd5348db087e015c01140c1231c010c05702390238c71a46d8471047081b11c011be7bc11108de08dd1c46e046d86f7aa691b610fa11b411b27bc11100ef08d808d708ca2c46a0468012318235823542350d726eef848d335c14b1ddfd7052c234823447048ca08d0014b35cc4679ae8dc,0x7d047c8623e00830410a41215ac8f72c6c26bde10869a6b711ec530ebd723d423d023cc23c803d423c423c023902374f11de11dc11b811da11d85b81ea43491d600e6388cf08cd018e0dc8e61d6d52fc7940c7046b0469012320af885011d4031c388e608e408e91537b0a48e81c4730473846e860574064730e56dc7b40ae97,0x869a230f9891735808e04248b00cd048a848a0489847f84890624442440243c24387120c11f2121a0419a35921879ccb54a9584507c200581a69ac90b0c48504849cc3af5dc48416920e120c06999c4829efd7ae6c85308fab00861834d11b89043dfac043020c11ef240c6648100c104808480047f8e23f823f423f03647d84,0x1238632438b48fb08ead707dc30434d35c90708fa022e6246c0febd7712341232123023f3995a011c94eb9]) (by decide+kernel)
def stopd9_8:=stops 32 [0x217f7fb7f705991ccc54e96fe1a0edcc96fa3f943df3265ed2647f489fb0400859102084748990104fa115830d092a15940c48fee13f608a90027eb8ff]
set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 396 2333 [0x134927642a208d9096b032809f42070c8d909f42d61f675f59667fd64dc4120a40d66d70a401799ff590b209ac2716b30bceb875c448a4aa6de423401520c5d1b5ede6cc6ad3b995b84b5ebb8d6fc4c25cad205914edc25ac0b20b39719a36e08119429093c4825c5d28d26cc423380811ac8c9af2ff4eb1bf9aafb7090bebd7,0x211a8090c50903283fa97a5b275c9ca533f84b5e40f0339a60cd6e07819249092ae249211a4b703c02d6512e3c9f5b83c02a4c72290cfe4efd656dde4294a90dac011c46ef3157f584b21f0594288991badaa0b29ac821f05942d6ef1b49f485225de6ccfe1d6531289465ac25ef0590cb89192a60590d641f782c81c7a25aec,0x8448ba72ef029e23343b6952ef086d2b10724f39309ca34129dcac8739b673928dc728cc123dab984881bbe17ff599d512610518a8823c6ba305180828c01dc017267d9051820937047be5e3237045ff2f24721f090518d6476d79c4a716852d0c170448228dc0e908c91875d1eb84de2e8c25cf59c663512292a9764ca4da6d,0x8924ce]) (by decide+kernel)
def stopd9_9:=stops 32 [0x344812353932238460bfbfbaa5fdfdc027e48c85910208474bfbfd945fdfdd324c416b4091048e020974049a244c88c1001662cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 836 2453 [0x869ae181ee679e4e25292b9b2a4e7496f407b86b54015acac298024e05ef2da80f70928a2802ac61284f4367354f9181dc382ec0b91b25ba5c419622e6e9b4203a96cc403f27eeafd626dee709b1a1da4e6299362757f90967369044b275291753a1483c013cbbc05c162659689d4a84821222d53f8fcc1a32a9ca472128f3f,0xfce6c59876e7399881a213c872b1467e52a14f4544d5d1b27492fe12ce553c9b76bdfa465935bde0911906451257209110c5246c2989ef0488c81ee0452f21ca06f05ccad0e50378d4d7c903782d70cbde06f19138c301ee597fce7de066840f5984a02def0334d4de4ab93a0334c8d8b3cd6207b8637ab92a127437b881240c,0x30104c8cb806509c59b101d01d49e4e4c428186f9c5960960913c4afd54aa0688bfa303a0cd88c12ce43903a07581130c0701604a0ce7c4e20901d066d936754611039818e5626120a78652612653ed213f680e805140c42780ef78914c85439764d228928903982c98ac8d64a7f291241f3769bde8dfe688c187695b25924d7,0x32805405e275fe598897487847200d21643a9b4135d25e51b01a42cb595ad0946fb4e7f5617d414d011ac272e1db976a581241b640fb21da4f536ea42b124c80b7339cb8b394a69dca8cc25e2bfd8c1f78a445b6f2cbc5c59e8a64a74bd482123e4bd4be494541356924a0398656a2daa6907cf62728a17d014cc1278256407,0x8eed56b452d16b429b02368403884c06915a5624b39093970edf3b5201c424894a923aad860fe9a9a475113b6430d39ce7265207d869257fe406902054059939b3b2a537f847200d266c412589749a49b29c4902e0d29406aff53e80693395ae9bba6f2a54aa4ea94af69b7b12742c7029a825202360bf966c4ac8d3100d2382,0x8a7a310d412828a7a2ca8fba40690ba56c65013e73235bd429c0a88de02e22fe4cc17109c8d36466ea0b890c20b89903442c9ac4bfe5cae026c4f28d5fe4857f264ac8db7820665c5936a290f0fe8040cd4db1f746c1031ebad6c3a3798a6e08dc1041030c09d0e019401a420964d62ce7397143483fa4a4d84f04f74adb407d,0xea0194d7c9b3ac9bbaf5c35d05585f6058f053a04a5047117f2cab01e80134201947178e29125693a74a43c2d200652ba6c27534aea4268d80ca11b2a9875636a85393d11c0a0930150013e11f4104a02b28bba442809f3599d6f027c7244b21201e82027c4097497692ce8b6a03ec40927a8ac6c29061c027cd2922a8a0a29a,0x5ae59ce404d0806532203d1e0134409019420214b7b527a2404d00720805e0883af15345c5591ca54a804d19]) (by decide+kernel)
def stopd9_10:=stops 32 [0x24d122644708c1152004fc859042feff6fee5132343b699021c35d9325c086883d06ed32024d1202470110ba38083ed1c041328e0238ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 775 2180 [0xadc01842ad801e801942a5028d804e82ad427d430264156804ab30c5591afc5588030855805578557054a1e2a3029b4294c2948b13b213ac14582b09a02888280827ac279c279827ac279827642640262c2608240001e82738271826f026dcd269511c82ab401842ab0d407a2c04f85460609556580fb0a6d0a1c025550634b5,0x23dc95d85c4f416261007cc0b1008c008f3599caede058855785570e29b8b145c07833e01626a693d0131858d81622a0f9e8f5e88e81576040b1009f00650a170a770a760aba0d62ae42a202a0429ec29e8290428d828b409a02890288c280c27d4279c2758260c25302404237833298ba79aa56aa36af4ad22bdea11cc2ae02,0x52159038205b856385631efd6bf957e019215625bca712c8cdd420648eed2fabf8192158a158804a850a840ac33df62b082afc03302ad82b04715122fe5381694ac148423c6503805b81b57f240c0330f7eb76560055f8bf81981560152a5bec066055f0556055e85469629bc2954565178bfa356503060afe4810066055e1ef,0xd7f2b540554095b0155259c55b055616d8c506056b8ac256b0efdec93695aa15aa02a82fe56105601682a81572154215a815a615a415a215a059c5468bf950414f814e614b214b014861a56785670566856616314602fe8cd282428742b2c2b280929a2fe0aa05649ef3a6a5761032429c8b4a572c8c25041676bf957e019215,0x5cc1b595ca11c678c5a6269e5a952a8aad1abdca0d8ae408910c5718aa3715c415c413ae13a015b815b205c0edcd1815007599c6f572b84462cae00c4e7847112ad04dee2b7c051c09b591c218d564656f0448856e9e99156323e656e04e7812b6c2b6831e9195b26b095aa2fe0aa9e714fa14e814b614b414882357a82aa4ae,0xbe82be44657b857384bd01089c2be030118237fcaf709d1021139acceb15ec232bd431914a95c4027815c413a204af41191c878c4a622ad44d023c6b886267c13c013a0af335eb8413c00ee00b90af23c5788578012bbc04f002142bb8300ca15d415da15d815d615d423715d23fe5749e2ba02b9c275c274025380920802781,0xb0c006409d8c03206ea4e98df2c2c266876932bd02ba8d6c4e9853085850582857e0449845d30f544523b160a1612161018b07380a34ae900e609920b060362c142c142becdbe8c5820aa3265c2c0c7780e80ae01de1b49a32bd82b90b13a4131c1604112418748cb010b0009d20c57404c4057f812bf82bf42bf02bec27482,0xba25197e590808f812c802c7c2c7835bc11f0aed0aec399820428eb163a163837fa9a4ea04cd0ed27ed5d603ec27502c6c276096341464163204b180b170b162c58a8acb140d3162601b4161a7b2c482c440a7d4d2bf43606d058805878587044a1a98546b0d5a2d19383c0380da008c02032857c0e2bacf00d215c21acacb0d,0xb2e0b230b152d55de5fe52cb84763165e3b010c62903b8b5c12cb82cb8465930591058a06d8c4a788e534b2d00430e8a7605c88caf11c59605958bf84b1d152ca82ca42ca02c9c3580d135d1b8af017fd70964c1626164a164823715de2fe12c8c56591008f858e001f9a9a57f163608f844a860d2]) (by decide+kernel)
def stopd9_11:=stops 32 [0xfeee838d7f7eedfefef28ff74817b686ad1025d2024d12264460bfaa47f7009190b2204108e8a234292510afc342725103d43568a25c1856b7f]
set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 586 2864 [0x811e045657f5acce08c302e02b49e69a56ca27423f2681208e0812bc55b0c14d0bd902002608e009905af9ce7d90470201f026e08f7cbc6201f00e18047001782080ca38e259f1464acb403e11d502386b2a9ebdbc56f342a0823b003a85902e00895b0c38632a9d04e259749a24807c09b8224ac5137025016b9b59bc5e79eb,0xdb9ce58ca236422084831ca478a58ea63e83335029e1a18a84647e21249053c023c22e9301c030d462692c9549f354b820740c6d31d4ed2efb626d0ea7e72c5d02121b366543469e4d2952c12c4d2ad441f701d42c9825a08a49d8c82068803a812d1acb21949a8481a200ea6719040d109b897f08ac0748ef845615d4af9460,0x858a8926a2824f1751a48fa68e9aaaca849378689deb101a2237434bb5fed02dcce6a25925d24453474d254fb408497550a86471fda084813133759c829e114924947869e8121b78212394253d5a5da5e263263a420730ced33d40f9b996a4f32b480bc143493a39659aa47e733541909afdb136c740b7007511829e11988a20,0x898807513db24833d32f8938d2e232feecd25125aa42ec69b5a1369876ba9e5655bdd91368769302e036970aab25d0da0ca2876a24ad4b94be4c5493701f60170041d20b39ce4c5d2029010b05909164a14ad4b24d2959cdf957ed7a15e8d0a8808ee354b9480a43d48170165f26d25c0348d6536756e03a99ce405202256c30,0x9d2abba02a0c9ebc9a76722a302568102a0034402dc202a03247be5902a0cacf5646e23544aff4d3512e6d583355563405418ed77f4e236b21c041c001a801918b0bfe0bfc0a8a095805c0e901146d188b9c618e51ac5e2e72306ed709bc81943722826f7104daca1e42e17367585c03a951b88fdd0bb227cbfca12ba975b71c,0x2a932308150104b9c4124520f9c332308150114bb3315ca8af25d8a]) (by decide+kernel)
def stopd9_12:=stops 32 [0x32108708d2c40f5424211a0a14608a90027e48cbfbfd965fdfbd0204ea100a0a188470405aa322384548017f7fb7ef107fba2cb7bf70e37f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 860 2542 [0x942f90536b9976c19c12f8cf17c417c217c0382630bdf0bde0bdd0bdc1c5ed85ed08cbd90bd80bd70bd62ecad36ba6afba825ea85ea05a904fa1e2f4c2f482f442f402da027c42f3c2f382f342f242f182eec46a753e15cc25da8ef72307cc3aee2f3438e81d214fa151c2f3026e2f280844bcb0bca1c5e4812034426eef857f,0x25805fc01f38ab9820a3bfc5fb9a6517ec7db4e12d8543e2f2c3178058206885fa8e2efc2ef8317e8041740bec0bd10b6b3dc9f30dcf05d03177a17787817401f386605d02fb02d48f17e61b9e5f905f88e2fc02fbc2fb82fb42fb02fb02fac2fa827d02f402da82da427c8353820217d217d0179418a542de04042f9c2f982f,0xfc5ec1aba05e86040efd6af3301c30187fcc0500bd1de286060206018e2d38d40829e0f83106b12d40f8a60106008600060f83103d94f6d032f5cf6ae831017f279de5ff85fe80829ccb0409f621bdf574509621bc18a0bfe0c0719ac1050bfa0bfd0bfc0bfb21aa2e08282cbfa0bd615b64dd1c340829acbf93d74d7d342a50,0x60a13f013ee5b4816c03e605b01306c3068306477b8c180c170c1211981878bfa2e7ad2aba3af9e9ff0982c182a1828182638c122be5fe88457a23a540ee1ff4660886080e303c77f83e0a2060615f0f8288181c181a183e0a2060605ec80d5b60a206041efa2854b03e0a200828ef18161814045491de05e860490fc2e05e82,0xd00b6f09f935b6e37e80d60c321de6188618062ffcf445573574542a60a88f41826185e146a1b530b830b430b0f033603304cd5d0940a033618563bdc05c8615061486140613861305158612969848184618441c149f1746fff9c50405ad010f8a461824184278c2005c0b61c60f860f05a9850d1e307430703048716dc16da1,0x4b0c4a3c12db0312477b9d6820078c48357188e3a08006230622863110308c10180400f17a216e013f45b71bd4080068772d74342a68a88f6188638100013c0c0328e3108098821880187e3bfcff987c187a187838c3b00d60c10194051830e80358f18726a61c0e81ac186e58c360c61706110e101c035830d430d030cc0f8b,0xa04dc0a306b618740183a182a01d417a613f80412809da6298075004f0629060b860a82989a18c510c503c6279a813c189c01d4010a189a3bc612004f01d000750610060e860e0610060e060b85f105ee05e905b884fd8e28140db027837680ea0c6260effb6854e1511f00464305070b631888023218283b5754ca07cc1190c,0x401682266a298be18bc18c260080014d01130b530bde3d6c0800dba044c34315405447e0c5d0080011300650b4100ea0c410c400c5c1dfe7fcc5b0c5a0c5900920c5800e00c5019a81240a042855016314431403094024801c8038030d430d028682f74f5b024837280e00c571de62b062a86069e2fec153c5447d21da61b062,0x8d818d600aa18d4010a185e0413c0aee00650aa02d25c04786348131a0318ce6bb18cc18ca18c8010a18c61830182c6a02a8298be18bc154058c4d3c613802a812f0610860f860f0610860f060c05f185ef85ea05b984fe86d5010a181c1812180017f80aa22a23f8631002a86309a810a01d4189a79c5b601318077bba656a0,0xc7e0c7d0263e01fd668c7b0c7a01a80c790263c0ff8a636854006311c30e07fcc782de0d4063b863b063a863a1e31cc74c6271e723749ff0b5a0c720c7102ff9b140d4063801f175c4f98de18dc18da188c188a186e185e185004bc183e182c17aa16e816e413fc5a493546cd20f4a5d3d3510d5c95f350b240aa4096e09001,0x3fe0c498c2ff98f05bc1892c6312030e42dd4d420c489f17542ff98f05bc1890c810c800aa90c7f3d0f531a83184f38a08]) (by decide+kernel)
def stopd9_13:=stops 32 [0x53cb23548b2341ba833e590126891322384608a90027e5fdfedfbcb2fe24e8696813f688550235e9023439a844a811c104fe8d087a04990848ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 670 3202 [0xddd4206e18fc2eabfe06e01cb883fe1881883c42ff924cba3491ada2902e446e0d0356e6b4ff818807f5bb20310f05ff22903104c94e9669b5c2552739729f5d4bfe8dc8854fb41cc69ff031020fef549f206c870a5936bbc8ddd41b205c1840ee1c1ff17837105642c942978ebd6b24ca4e6ca51bfe8654f341cb6815909dee,0x4e8ce519125464a697f4a6ada55078ba04e8ee6bfea201c1f40236b21c3cb0c1e0aa8097205de21a98af92b94646518224b198848591750e8da20181c3809bc1410826d7e1c34183847e710d4c12a3061ccb5a321ea1906be0dd9f0c1a1008e237798b5d7c2ffe47c1a169dbfeb103700bd145699c1fd69103707fc5549f5a8,0x9c3888354832a830908f255565c6fd107252d27b553d114a1010730659af81722348914f33969c12cf8f5e1f441c401aa019501844cfeb81dc2449a4d24f243e70d4e008e0c20023c237fd62513ac047021b480d11c08e044f5057f27e712354abfa8c183b9464d57c413a3e260e413a00d10205b8409d0e01e87ce80650c912,0xf2ad4ed814eee6818d07130657055615cf20634704b35f0f04015c06344e9509743080f41bc1ce40e93c5a93a0748e58fbc87a3e52eab5ab6eeba80e90abf91f481c481958155455383c077c0e9011c020328492793672849bc40ea9e2be9dd5be40ea855f07cc3d63620ea856d3994713a9bdd524e0a54d895b44127d3e37a8,0xd0b91954e509772ad0a8fccc4efd6e540ee1c8fd6b748bbfee0ac4ba73c3d232afb81f302e446ffdad52138d44aa4e28fce092a023834b1a81a2237fcd64f81a21048231126974bcef06885c04705d81d02dc46ffb249b29f083b22c403f1c6256ae914c03e60ec9e0e6be1be08920ec8e30aada9bc54d138b527418d09bf329,0x28d0c707cc0f33226c50118645c59023031c7bf9cd8832e008c1aa4d1a700bc104065351a59e968ab4eada8d7215e7d0118114e101a388dac87160715065b2c30a02c982ab825e824100460ad2e5aa8acda0e9f4b352cf568d1ba7d03e60460608919945138b89824cca772ad0a8632d025e06f711817335a84acb4ee55a15a7,0x1aa56fab6ea381e639a0ab6]) (by decide+kernel)
def stopd9_14:=stops 32 [0xd545c48fec0effca97773f126a34167f9104c7f489fb04548013f464b8708c4fe8e7611959d1ce42310ba5c28462bf473708c48e8c88e11520048c591ca42b3814f7f]
set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 379 3316 [0x12269273a3ab09154964989cffac41372525cbe55c746c707cc1370b27d0e3826e3962d855d14687c8d513b39089380e117fa2b8a8250d2e5d6976ab728dd86b3922a007cc0e1105a2b78824ce081dc5b517fc0b9026f0e2603b8476c53fe109bc94ced614792d1b836cd3b06cc28f09ffd66715af526cd5b7444dddf0826413,0x69468652fdf27641b7208b99efe65e3703c07bcde144e3e2991a4f7a55eb5dfffa811735cb32a7dd8bd7822e14db414f9f5bdd5ed5ad6e69d511490715a41711b28c1f30eb339181725ae047827fcbc8cdad3e1081dc5aff9389186d02dc27597f4729b5bb0840d12d5fe197337a3711883ac21b596ebb97fa34249262e9b3fe,0x171b5b8244cb5cc2e4f5dd3126ed7222a832373febfeb306624dc0941314692c8250078a5ffcba889a472189697fcb28e2434537272ba896b2ca247404a022a4716b21564121008c49c44cdfad280d6b38bb63d140e80b9336df5443ce9ae11305251a484a4a02e4389b5cdad727009e601569addfc85c02b87fa0757fd4aef5,0xa2dac1a8ccc21535cc992]) (by decide+kernel)
def stopd9_15:=stops 32 [0x657dfbc24d7f7ef48bfbfbe45fdfddc2fefeec0ff7ef00a91a08810e84802380062fed3fe8a41d9410d00bfb801fae001c8c8bfbfbbf780fcff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 986 3387 [0x26686f04543010c04b5eb2c80ac655c5c5f3961839a00ac6739f73716b16ab12b800c0123e00ac675911d81162787dd07d30723071806682c30b82cb02b002660245856e48f002b06f00e643b719ac2310ab417a24296b8852240573262cf88fa5c09819b7ce48a72eb4ac44cb39c93cc95584d5b3e528753a2fac2296371279,0x3e02d401646a9b672493d1a29e8907342528c8a5729a8a806a7ead56bf1a015823b417181c901c641dd01d88cebce739ce5a39c80ac0c73625096297a9c0901800734ce73e93e63a9d8a79eb29ab7af440300402b002c84924d247605e1f741f4c1c8c1c602b0c2e6726015829a93aae72e56674476840a0392038c832f82cb8,0x80d32b4f0556f5c7500b26b96be739cfb39016418e6d9d2627aadc2b90059339c9715e732a16ad9ead6e02c802b15135523ef03ea05eb7ce726b70164ce73e07add3463a64248b23c3ef03ea02b0824616e02c802b003983661eb7cebcfa5862e05299f4094052846d70edcdcf3df2029431084640562ddfce758cc610305be7,0xeae9e9c0a30602a0464778455840a83eb038d83550330030c9acc120e739ce5a39c81400c7362fa921e892af6513887268d7a30a902b80ae06ac0f00eaf02800178c99f5e7017045d51f56ef456312ba12400140164974a34a44aa4b84d64d74ea4eb491dc1166787df07d50725071a06692c30c02b102671931090a27d89994,0xfceaa201780280629649852bc80d133e3880b825da9bead9c8ab4104b3901ecf790ca546c07b1da6427da48fa1f84f0e4e585643d4e0f01df201ec0194c16bca5d0140164d6efe72026859097494403a0d6d58c9a0f071001d00178d16b46a2a92c991aac6c07408d9589729d8920287e03c39316158cf448d3e371028028e9a,0x6c166415981340123ccefe82d100bc45f4408e16ad53744d00e202304b6adea0194de6b7aac98b596739ce72d1ce405e0639b115d45c5185472d6ff5fd1f8ec55b1d344b54a0950bd4c3539d7655d9d133e12bc1242494ca4d64d74e04ee4913445513b44f511e01168787e207d70728071c066a2c30d02cc02b28267824719d,0xa2e6b3d1609b624fa497344571cc08809d6f935c5626f25d50d1342011076496b5cc8ad1c0cdcdc04405935b3948c3b53a6d653f5d161444fbe4c0570ad2270f2eb4e2672526a8e2be7a296bc44dd9ce4ca4aa4dda402abe9fa556956a7a29e9a8caae3ac2eb0caf86be2a2680257c248823c422b020581f601c741aac198418,0x576467652a405714a7bf2136f49616a16a24e8d1a22d81f904f984813677f2e2fd6b36f9a64527928927e53bbe04d8a521d5d5c5134401366b97350d3f617343026cef938bc0f01935b39377e620a88e33a4cc4db4ec4aef50455cb459ef924602a21054605116a0fc65b96739777c9984b14f6d41c6975d91d7ef40f0044ca7,0x488012a149470d5bcbd10254ef99c4ec8543d9b8b80951fa43e757b452d1abb0254d733e818bf7cceb7f6662402b84693df469025c7193daa49ce9ec9212b35c568d452c852184b09df025c2728d9a21e78b7772967202b844926d204b969ac9ad012e334ca4f655e0fc4b1150cd03c015635fd51a4b00e025cd72568c2a34aa,0x2ce739cec4924da632652490256a5b25e25fa480bb1da622519a48a92ca53e817f31271a7ca488a252895ace56ca9faac6ab6a8a5c09a30962004c09240aaa2ae8bea2fe8c9a3568e7a3a2905a41ab39c91e4116e787e507d90729071e066e2c30e02cd02b38269824819efbac27c45557f5a7514b61]) (by decide+kernel)
def stopd9_16:=stops 32 [0xb3c34206c11aa0c11a2114325608093448bfbfbe45fdc23fbbf7b0548d0b2aa43510d095aa46b52a456d0d0a59fe002251dfbbfbdf8020bf865f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 724 1169 [0x8e03ebfce2e982974b12c877c92600540dc40dc20d870d850e8d2dc91e254fbb3a303a2c3a283a243984395c3a20392438ec3a1c38c4389cf5a8d440d21312a3a183a143a103a0c3400333030f02fb82e482c5829142690258c013024943a083a043a0039fc39f839f423cc22bc20641f681c7c1ab019981874166c15a013502,0x1bd21bbe1bba1d2c1d2a1d28579a0217de174e172614bc134a00a81b8a1b861b5e1b5c1b461b2e1b101b0c1ad01ace1d261d241d221d2011e81170787e607db072a0720066f2c30f02ce02b4826a84747873c073b002a07329df39803960966f1ca258e440e3c00541c6911dfaf01503840383837dc37a0377837703454ac68e,0x60291c269801503a7c3a783a743a7023d422c020681f701c841ab4199c187c167415a8135823a3c01503988396431c9477ce3d25dd69a4677ebc0540d160e9b0e9a0e9902666861e858b85231692ca77c92700542df5bb39e439dc38b038a03a603980396038d438c83a5cef9c881c781c6a1c581aae1a9c1a8a1c221c1e1bf0,0x93f2a371c362c953f6f45c0540eab3f2a391cf3ab4a3aa83aa43aa03a9c358e7b0e7a0e2d00570e2d0d4f3d3a384c384837a809bc079c5d405ca852f96269cf4eb5cdc60d8a0d89359ad21172787e71d6188015acb72f4a80543be7530752872c87521df3a8c38f438c838a035183a883a843a80af3408333830f82fc02e502c,0xcd00c410c400bf30b1a0a1c00900928362a22e81fa43ae8d675c82b6824b0aceb8099d6e1a1dbe71bccd14ca5b0fd4af1a532875b004804ce220275a875a86d66f16667861f9cee9ad7f9577f1facec0540e8f0eb40eb33f2a015c3ac8704eb10aa90eb00eaf00720eae0ead35ceac35f7ce8f0e7c25dbbff951c281bc278ba,0x853115f56b2602b96f8a6a09b8e290e240ec30eb60ec800573ce015c27df09d8e1d8c1c46188419dac55854bfa322ec1fa8d6609d8a1d8837fe29988769337cee668a660ec30ff26711875a9b151d6a1d841d821d801d7e1c4418d240ebe00900ebd0ebc362a7143600f4156800ca1d7617e604b1a17f28703494f528a1b0cd1,0x39076a8ecddf38a838983b143ae071338a83898d5c58e853212d827600e3b50015c3350311c71da613ef80ae401476907128762075b8635543b4475ae38943b403b3cb1d9413352c3b383894334c31102c70298c3b343b3026763075f86a10e357d47659df664dc765071487120693002b95f51a481d92430dbccd20c431c58d,0x819cc18883b803b7c31dbc6b3b74167c15bc135c12603b3c023cb19d6748be01f3023c38cc38bc09db81db81db21dae38e2e0cd70c490b1e0a750c33906f71aeaa09db66bb1b22a1738b83b683b6471b22a773b73b603b5cd6e29d071d964b84ec21df7fc02b876a0e34e8ed60a730ec825fbe13b047602b866a8624069569c5,0x27739acce3b3438c029e073fe6d6a91917a10383872c06af067406233598276816c3e9d633a45f80f9e1f4718076e0047876e076d076c0e3b983b943b483b3038cc38bc349c3b903b8c3b88023c099b016d816a8010a18d200ca1dc213541a504ef466c05b605aa0590058f853b853b04d504b304948047845e040d8e1cac1ab,0xee825ea759d83672f577c]) (by decide+kernel)
def stopd9_17:=stops 32 [0xd60488e240ff4689f4b20a5a34502859e892e59085d1a0d1c88d1669644914fe909c644fdc7039e8d0f893835746b93845711fc24d122df911c3043c57f]
set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 437 2346 [0xd050c7202bf97bc17534a53ea3bd0d67799dcd1827790bf9de22b31cc0f38f85fcef00eef3198e20499b59bc599b618e073d6591853e8ec250018bf7c2500c6ad38eeb0c6948591053e1692ce05101ddc73efb9c776960df03bb03ba409dcc77f5dc775860df03ba83ba0ef84ee50ee93be60860349c0964214f25a410c0676b,0xbc807283c18632b5ce370cdc0c78099e0a1dd06b964a14fe6849b9845077c27821acce3c0c31dfa1de01dd077c2781002a07529df3c04060026e377c1800f000c7403e2c9029f80600d7a529f51c7a1dfe77dc131cc3bf03bbc3bf839003bf43bf0478cefb17f09df41df21df01dee18e81dec38ef50eea0ed30e3f0e3601750,0x2802542854205638bf958c04221b5d3392c3c40098fa1e1e1e1c158e158c016e18e45359bc599be18f8732c9c2a0c31bdc7869ae13c30d62eecccf5f580161adaf5e9eb9dd61da81c841c821c721c701dd01e161e141e1203941e061d901e021dfe5bcee80ec800540e590e3d0cdd0c790f080f070b260a822d2d703bf83be83,0x1d641e2a1e1e1c941e38080a04f1b0f1a35dc0f4002b800587591df86e3bb4391cf00ae03d01e3218fe07c594854300f400591ad3e02b87270e3ac83c6094ee81c78c078a07870774813c5cef9c9a0719e2c1e2a1e2801a2016e4b81a2158e158c151204eec0ed50e4c0e46007502110f130f120c7f21b8f1100b70d070c7e0b,0x566b3ca8cc974f7583576f41f0990a1e5201741e0e4b9e501e4e15a01e4c5a72d879287920696069588c25651692d201741e4007dc6f3c183bb83968394834a80667006410e2cb42b248606506fd731e4604f22359e421e403b25a030a9c782872406d72ca82a1c09e3e048a43d6671c9e00ae6b84f1e0f050f1d1c02b929e3a,0x81741e601e5e1e5c15a21e5a18f2c0ed60e5311bfee2eb02b2c081741e]) (by decide+kernel)
def stopd9_18:=stops 14 [0x171a0126296971606a241264fe88ea0c3c0c2d7f481269fb8905f51a18f24834aff]
set_option maxHeartbeats 0 in
theorem stopl9_18:stopL9 stopd9_18:=stopg9 (stoph 150 3889 [0xf8aa2b5c0bfee080c9fcced73f84d5a2cbc2b5887ae6f718825aed710d46b9c34e2cb82b54b59843e6e4d635aee952ab2a7159e00ae13ef849525c512092b38da997ef849d80a812346569777c12308ad1032955614ee1a8acd2c0919aedddca6d577cca5212b4070c7e256612ab49af5902e425a8209011c73b02e446ff9065,0x35c9b8244e571b944202802b96873afdf08102706cec2040ced73fcbc92ede90977eb4a7567568420308c8]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++stopd9_3))++((stopd9_4++stopd9_5)++(stopd9_6++(stopd9_7++stopd9_8))))++(((stopd9_9++stopd9_10)++(stopd9_11++(stopd9_12++stopd9_13)))++((stopd9_14++stopd9_15)++(stopd9_16++(stopd9_17++stopd9_18)))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 stopl9_3)) (LA (LA stopl9_4 stopl9_5) (LA stopl9_6 (LA stopl9_7 stopl9_8)))) (LA (LA (LA stopl9_9 stopl9_10) (LA stopl9_11 (LA stopl9_12 stopl9_13))) (LA (LA stopl9_14 stopl9_15) (LA stopl9_16 (LA stopl9_17 stopl9_18)))))
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 31 [0x24c24190380c02a0007e11816080080e8140980219804f8b82b06c3a03c1900830b85412028060447f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 937 1092 [0x6739ce492738ace76eacebe73946a8b39cb34e7a6ace75ca9a4bca75eaf4ad203319ce73cc56739c9bb2ae8ebe7393c6b39ce7639d659b56739d7cac4e68a775a2ce42462c9dca80660b46ace71cad72ce7394d68b39ce5aa73a456739ce73af7e5274ebce739ce4d9855cb5d1d7ce739ce439d89665570d6739ce73af8ad16b,0x59ce7f9a2fc288e27a6a709be9372825ae88d16739c9f55f6567208f05af9ce739ce4e8aefe90a62a792499a30a811e35cb2ec9749215f2d025c673ae59ce73964e8b39ce5aa4b203319fbeb5f34139ec9c93b5930abe2a509d7f3d6739ce726e3ab63ae59ce589acbb39f89194d24e7c6ad7ce562739a29cf84e49daefe8b59,0xea5a412619259a4b5d37a2ce739ce53253a5f263a6ca6fa7aa490a2728b7a32a8e3a3be919a4d6b5c11e0168339c824c204a14fbf4e139d72516839ce739ce739ce5e20b411120344ce4220b0031ce723b1e8a04afec920930e13393a53d5247f516b9648ba27a8b7a30e8d8a3b6909a456b3db5113ca3ccc6a259d70823c75d,0x2540c73998d46e28d2e13793bd240d3fe495025812b945ae592568a9a3168d1a3b28ffa45a924a4ee94da5aa977ac82cc6519c72259309a690eb823c02cc02541672c139ce3482dc16c4fd482cc13345ad1b9477d20d48a527b4ad5073ae4b753b39ce40b73392892a92c9769789a89de922e8b2a4be958ac80ea102c06739fc,0xd2c12c53013553ad2485145459d18947051f9491d26d4a6d2b74b9d3094d0d35f45ae409500b30f939f69cdb482582a4ab4e75c98ba716739ce4f24fa5aa6127ea4a0a2c68b9a3368e9a3d6910a48e93aa522971a63a880660811e016e012c0e24ea73693923e816617a73ae4cdd0739cfc416e0827396e92b69ce73903b8088,0xcba372bbe75d017616567a2d72ce4eda3f68fea46a927a4a2942a50e955a5b296da5ea993a68a9bda73a8962d13673ae40b6008584083053192694a63a483a29ebd27393068d7a05b03ce9c5aebfd32d4e15167208f1d17c9c6927a80660d2a3ba917a512969a64a811e0197095a73b1c90b59c69c875d94ace7205c84524924,0xfcd41345ae408580b6105205d8a12a539366b266d675c997a76739c9b49c4b34bb4d2552936d3e5244513d45ad1af46c521b49452a54b6d32f4e6d3f359015c2041802ec30932905b0609c94d593be8b5dadac80cc16739ce5a20830f1ce422085831ce48248a4924fa41e0325051161459509729ae9cc9f89fa924e8b6a2de8,0xa462950a5ee9aba7429f6a88aba203300ab196492c9749023c11db4590344cebb575908e44d25aa5b24b2753994901980654c49e4922a8a0a3328eea306811e0b205b8033090d032a2774b3516bb8f4f0541959cf47e2412a92ad30d32d37456b4913457518b473d1fd487d23b49bd2714ab52c54bed3234d3d36d4e7d3bb4,0x88a94b64cf4d0492945651b1477520949452c14ddd3c150354654033111057c28a9cbd49023c1495903b8276bae3441122c94295c99099294a9ce71275240660142088a282bfa411e0b205c864d1bf47ad233495d00cc02842a35962a9cd5539f4fad6bc435d13294c94e9829849b09e8921289ca2ca8c8a37a9]) stop_cfg stop_l_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
def stop_d_11:=stops 1 [0x1ff]
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nx:=stop_x_10) (stoph 20 1092 [0x2ce739cee8b39ce7eaa2a0eb39ce739]) stop_cfg stop_l_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 12:=lowSearch stop_B stop_l_11 (by decide+kernel)

def T_raw : Nat := 18326216447736663235
def wit : Circuit := ⟨[⟨.and,[4,0]⟩,⟨.not,[6]⟩,⟨.or,[2,3]⟩,⟨.or,[0,2]⟩,⟨.and,[2,7]⟩,⟨.or,[1,8]⟩,⟨.and,[4,9]⟩,⟨.and,[5,12]⟩,⟨.not,[11]⟩,⟨.or,[3,10]⟩,⟨.and,[1,7]⟩,⟨.or,[13,16]⟩,⟨.and,[15,17]⟩,⟨.or,[14,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127913__k14

theorem PEqualNP.Outside.V_meta_127913__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18326216447736663235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18326216447736663235 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127913__k14.upper, PEqualNP.Outside.V_meta_127913__k14.lower⟩
