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
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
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
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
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
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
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
def g_bank:=gB [0xfff0fff000000000ccc0ccc0ccc0ccc05550555055505550ffccffccffccffccfff00000fff000003330333033303330fcfcfcfcfcfcfcfcfff0fff0fff0fff0,0xcc00cc00cc00cc00fc00fc00fc00fcaa00aa00aa00aa00aaa00000aaa0000033003300330033003030303030303030fffcfffcfffcfffcaaa0aaa0aaa0aaa0,0xfafafafafafafafa0f0c0f0c0f0c0f0c222222222222222200f000f000f000f00c0c0c0c0c0c0c0cff00ff0000000000fff0000000000000eeeeeeeeeeeeeeee,0xff50ff50ff50ff50cc00cc00cc00cc00f0f0f0f000000000ff55ff550000000000aa00aa00aa00aafafa0000fafa000050505050505050500f000f000f000f00,0xf3f0f3f0f3f0f3f04444444444444444cfcccfcccfcccfccfcf0fcf0fcf0fcf08888888888888888333333330000000033cc33cc33cc33ccfaf0faf0faf0faf0,0xcccccccc000000005500550055005500ff30ff30ff30ff30dcdcdcdcdcdcdcdcaaaaaaaa00000000a0a0a0a0a0a0a0a0fc00fc00fc00fc005454545454545454,0xfffcccccfffccccc5554555455545554ccfcccfcccfcccfcc0c0c0c0c0c0c0c03c3c3c3c3c3c3c3cffccffcccccccccc0f0f0f0f0000000050f050f050f050f0,0xff33ff3300000000f0fcf0fcf0fcf0fceeeccccceeecccccff0cff0cff0cff0cfcfcfcfccccccccc444ccccc444cccccfffc0000fffc0000eecceecceecceecc,0x5550fff05550fff00000fff00000fff0555000005550000000000000fff0fff0000c000c000c000caf00af00af00af00ffaaffaaffaaffaaf000f000f000f000,0xcfc0cfc0cfc0cfc055555555000000005544554455445544fefefefefefefefea8a8a8a8a8a8a8a80a0a0a0a0a0a0a0a00ff00ff00000000dddcdddcdddcdddc,0xf0c0f0c0f0c0f0c0ff000000ff0000002220222022202220ddccddccddccddccaaa8aaa8aaa8aaa8eeeceeeceeeceeec77707770777077700300030003000300,0xddd0ddd0ddd0ddd00ff00ff00ff00ff0000ccccc000cccccaa88aa88aa88aa88fcccfcccfcccfcccee00ee00ee00ee00ececececececececfffcfffccccccccc,0xcfcfcfcfcccccccc333033300000000000cc00ccccccccccd0d0d0d0d0d0d0d0faf00000faf00000323232323232323200ee00ee00ee00eecceecceecceeccee,0xbbb0bbb0bbb0bbb000000000fff00000fffcfffc00000000111011101110111054fc54fc54fc54fc888c888c888c888cfcfcccccfcfcccccf2f2f2f2f2f2f2f2,0xfaf0faf000000000fcfcfcfc0000000030f030f030f030f0bbbb0000bbbb000088aa88aa88aa88aafafafafa00000000888a888a888a888a44cc44cc44cc44cc,0xfffccccccccccccc0404cccc0404ccccfefcfefcfefcfefcff30ff300000000000f000f0fff0fff0fafa000000000000ffc0ffc0ffc0ffc0f5f0f5f0f5f0f5f0,0xfef0fef0fef0fef06666666666666666003000300030003033303330fff0fff0c0ccc0ccc0ccc0cc3310331033103310ffccffcc0000000000aa00aaaaaaaaaa,0xcfcfcfcf00000000aaaa0000aaaa00000e0e0e0e0e0e0e0e333c333c333c333cfff00000ffff0000fffc000000000000fffafffafffafffa444c444c444c444c,0xdcfcdcfcdcfcdcfceee0eee0eee0eee0cc0ccc0ccc0ccc0c0f0f00000f0f0000bbbabbbabbbabbbaffdcffdcffdcffdcaaa80000aaa80000dd00dd00dd00dd00,0xff550000ff550000fefe0000fefe00003330000033300000cf00cf00cf00cf00030c030c030c030c03fc03fc03fc03fcff500000ff500000f4f4f4f4f4f4f4f4,0x3322332233223322ff22ff22ff22ff22cececececececece00ff000000ff0000000c000ccccccccccccfcccf000000000f0c0f0c0c0c0c0cfffccccc444ccccc,0xc0c0c0ccccccccc7070707070707070c0f0c0f0c0f0c0f0fefeccccfefeccccfff50000fff50000000f000f0000000030c030c030c030c0bbbbbbbb00000000,0x30303030f0f0f0f0faf0f0f0faf0f0f0000cccccccccccccffeeffeeffeeffee5555000055550000fc0cfc0cfc0cfc0cf8f8f8f8f8f8f8f800fe00fe00fe00fe,0xfffccccc000000004440ccc04440ccc0eee0ccc0eee0ccc0ccf0ccf0ccf0ccf033f033f033f033f0020202020202020288cc88cc88cc88ccff0fff0f00000000,0xffccccccffcccccc3230323032303230545054505450545000f000f0f0f0f0f0ddddddddccccccccff50ff50000000000000fff0fff0fff0555ccccc555ccccc,0xd0c0d0c0d0c0d0c0000fafa0000fafa4c4c4c4c4c4c4c4cfff0fff0f0f0f0f0cc30cc30cc30cc30ff3cff3cff3cff3c7774777477747774f3fcf3fcf3fcf3fc,0x5554444455544444aaa0aaa0aaaaaaaa22aa22aa22aa22aa003c003c003c003c8c8c8c8c8c8c8c8c000fffff00000000ffdd0000ffdd00001110333011103330,0xaeaeaeaeaeaeaeaefdfcfdfcfdfcfdfcaf8caf8caf8caf8cf0f00000f0f000000330033003300330eeeecccceeeeccccaaaeaaaeaaaeaaaefaf8faf8faf8faf8,0x222a222a222a222aaa00aa0000000000dddcccccdddcccccaaac000caaac000c555cfffc555cfffcfff30000fff30000f0faf0faf0faf0fafffa0000fffa0000,0xbb00bb00bb00bb00ff44ff44ff44ff44fdf0fdf0fdf0fdf000ec00ec00ec00eccc40cc40cc40cc40cccfcccfcccccccc0f000f00ff00ff00aa22aa22aa22aa22,0xaaaaa000aaaaadcd0dcd0dcd0dcd0bbb03330bbb03330aaa2aaa2aaa2aaa2e0e0e0e0e0e0e0e0c3c0c3c0c3c0c3c0f300f300f300f300000a000a000a000a,0x500fff00500fff00303030300000000fff0fff0ff00ff00ccc0ccc0fff0fff0c030c030c030c030ccc00000ccc00000c300c300c300c3003c003c003c003c00,0xaaa22222aaa22222545cfcfc545cfcfcffa0ffa0ffa0ffa0ae0cae0cae0cae0c050005000500050033fc33fc33fc33fc3332333233323332ccffccccccffcccc,0xf030f030f030f030ffffffff00aa00aaa0aaa0aaa0aaa0aaa2a2a2a2a2a2a2a2dddddddd00000000fffcfffcfcfcfcfcffddffdd00000000cc44cc44cc44cc44,0xbbaabbaabbaabbaa0f3c0f3c0f3c0f3ca0f0a0f0a0f0a0f0fc54fc54fc54fc540000fffc0000fffcccceccceccceccce545c545c545c545cb0b0b0b0b0b0b0b0,0xfc00fc00cc00cc888088808880888000fc00fcfcfcfcfcaa00aa00ff00ff00afa0afa0afa0afa05f005f005f005f000022002200220022aaeeaaeeaaeeaaee,0x77007700770077000f0a0f0a0f0a0f0aff54ff54ff54ff54babababababababaf8fcf8fcf8fcf8fc0000ff500000ff50fff44444fff4444422222222aaaaaaaa,0xfcfcfcfcf0f0f0f033003300ff00ff000ccc0ccc0ccc0cccf050f050f050f0502222222200000000fffc0000cccc00005050f0f05050f0f0f4fcfcfcf4fcfcfc,0xfafaf0f0fafaf0f073507350735073505454444454544444999a999a999a999a555c555c555c555cbbb8bbb8bbb8bbb80033003300000000c0c0c0c0cccccccc,0x5f505f505f505f50ff11ff1100000000fffccccc000cccccfffc000c000c000c555ccccc444ccccc50dc50dc50dc50dcdfccdfccdfccdfcc5554fffc5554fffc,0xaaa0aaa0000000008c0c8c0c8c0c8c0cbb33bb3300000000ccc0ccc000000000888ccccc888cccccf0fcf0fc00cc00cc303c303c303c303c33303330fffcfffc,0xeeeaeeeaeeeaeeea4440444044404440fe00fe00fe00fe00ff0fff0fff00ff00f000f000ff00ff00aaafaaafaaaaaaaaccc0ccc0ccccccccfff5fff500000000,0xab00ab00ab00ab0055aa55aa55aa55aa0504050405040504bbb00000bbb000001010101010101010f7f0f7f0f7f0f7f0fff8fff8fff8fff8aaacaaacaaacaaac,0xfefcfcfcfefcfcfcff04ffccff04ffcc3f003f003f003f000e0c0e0c0e0c0e0c00fa00fa00fa00fabbba0000bbba00000303000003030000fcfc0000fcfc0000,0xcffccffccffccffc3030303000000000aaa00000aaaa0000040ccccc040cccccfefcccccfefccccc5a5a5a5a5a5a5a5aff4cffccff4cffcc00ec00cc00ec00cc,0xff10ff10ff10ff100f000f0000000000a0a0a0a0aaaaaaaa00cf00cf00cc00ccfff3fff3000000003f303f303f303f305f5f5f5f00000000aaa8aaa888888888,0xf2f0f2f0f2f0f2f0f4fcf4fcf4fcf4fcfcc0fcc0fcc0fcc0efccefccefccefccfd00fd00fd00fd00acacacacacacacacfac8fac8fac8fac8faff0000faff0000,0xc0e0c0e0c0e0c0eaaccaaccaaccaacc55cc55cc55cc55cc040c040c040c040c00dc00dc00dc00dca0eca0eca0eca0ec5f4c5f4c5f4c5f4cffecffecffecffec,0x55540000555400003f3c3f3c3f3c3f3cfcdcfcdcfcdcfcdc5c5c5c5c5c5c5c5caaa88888aaa88888bbb0bbb0000000009990999099909990ff88ff88ff88ff88,0xfffc000cfffc000c000a000aaaaaaaaaaa00aa00aaaaaaaaff55ff55ff00ff0000aa00aa0000000055ff55ff00000000ffd0ffd0ffd0ffd0ff03ff0300000000,0xf0000000f0000ff02ff02ff02ff0256565656565656565700570057005700a8fca8fca8fca8fcff0aff0aff0aff0a51505150515051504544454445444544,0xf0a0f0a0f0a0f0a0fa00fa00fa00fa003333000033330000aa02aa02aa02aa02afaaafaaafaaafaa555a555a555a555af5f4f5f4f5f4f5f40f0c0c0c0f0c0c0c,0xfcf4fcf4fcf4fcf4faf0000000000000aaa00000aaaaaaaafff5555500000000c33cc33cc33cc33c0500fff0fff0fff0000cfffcfffcfffcffffccccffffcccc,0xffffffff00cc00ccf0c0f0c0c0c0c0c0ff30ff30333033305554555444444444ff50ff00ff50ff00bbb30000bbb30000882288228822882200000000fffc0000,0xffccffccff00ff000fff0fff00000000ccfcccfcfcfcfcfccfcccfccffccffcccfcccfcc0000000000f000f000000000fc30fc30fc30fc3030fc30fc30fc30fc,0x55f055f055f055f0cdc0cdc0cdc0cdc0ffe0ffe0ffe0ffe00f0e0f0e0f0e0f0efc00ff00fc00ff00cccfcccccccfccccff505550ff505550c8c8c8c8c8c8c8c8,0xcc00cc00cc00cc0ffcc0000ffcc0000fffcfcfcfffcfcfc03f003f003f003f0aafeaafeaafeaafefefefcfcfefefcfc0cae0cae0cae0caefcfefcfefcfefcfe,0xffa8ffa8ffa8ffa8dc50dc50dc50dc50f5c4f5c4f5c4f5c4f500f500f500f500ff32ff32ff32ff32fff2fff2fff2fff200fc00cc00fc00ccff4cff4cff4cff4c,0x6660666066606660dcdcfcfcdcdcfcfcfefecccc0404ccccffffff00ffffff00aa00ff00aa00ff00f0ccf0ccf0ccf0cc0fcc0fcc0fcc0fcc5070507050705070,0xaaa0aaa0fff0fff00f050f0500000000af0faf0f0000000000fa000000fa0000fffcfffc000c000cfff50000000000004444cccc4444ccccaaa0fff0aaa0fff0,0x88a888a888a888a8aaf0aaf0aaf0aaf0ff70ff70ff70ff70aaaeeeeeaaaeeeeebbb3bbb3000000002288228822882288fff333330000000030303030fcfcfcfc,0xf0fcf0fcfcfcfcfcff0cff0cffccffccfffafffa00000000ff30ff30fff0fff0cfcccfcccccccccc0f0c0f0cffccffccf3f0f3f0fff0fff000000000ff30ff30,0xcdcccdcccdcccdccff04ff04ff04ff04faeafaeafaeafaea0000fef00000fef010fc10fc10fc10fc0300333003003330f0fff0ff00000000f3f3f3f300000000,0x55fc55fc55fc55fc4454445444544454fafefafefafefafe0404040404040404fbf0fbf0fbf0fbf0fff4fff4fff4fff455444444554444440000fefe0000fefe,0x5566556655665566ff300000ff3000005554545455545454faf2faf2faf2faf2aaafaaaaaaafaaaa5500ff005500ff00f5f0fff0f5f0fff0ecfcecfcecfcecfc,0x5d0c5d0c5d0c5d0caafaaafaaafaaafa40cc40cc40cc40cc008c008c008c008cfefafefafefafefa1100110011001100fcfcf0f0fcfcf0f0fff0f0f0fff0f0f0,0xfcdcfcdccccccccc73dc73dc73dc73dcfff0ccc0ccc0ccc000ff00cc00ff00cceeaaeeaaeeaaeeaacccc0000cccc0000aa08aa08aa08aa085544ffcc5544ffcc,0xfe00cc00fe00ccfa000000fa0000000504ffcc0504ffccfff4fff444444444333c333ccccccccc333cfffc333cfffc333c000c333c000ccfc0cfc0fff0fff0,0xddd0ddd0ccc0ccc0f050f05000000000af0faf0faa00aa00238c238c238c238caf0caf0caf0caf0c50fc50fc50fc50fcffdcffdccccccccc008c008ccccccccc,0xffc0ffc0ccc0ccc0bbbabbba00000000c00cc00cc00cc00ca0b0a0b0a0b0a0b0f0f2f0f2f0f2f0f2bbeebbeebbeebbee00fc00fcfffcfffc03000300ff00ff00,0x73707370737073700f3c0f3c3c3c3c3ccfc0cfc0ccc0ccc05550000055550000dddcdddcccccccccfffa0000aaaa0000aaafffffaaaaaaaafffaaaaa00000000,0xfaf0faf02320232023202320ffdcffdc00000000ffdc0000ffdc00003320332033203320a8a0a8a0a8a0a8a077447744774477447730773077307730,0xff0cff0c0c0c0c0c3f0c3f0c3f0c3f0ccf0ccf0ccf0ccf0cf3c0f3c0f3c0f3c0faf0faf0fff0fff088888888ccccccccfaf0faf0f0f0f0f0fefcfefccccccccc,0xfcf0fcf000000000fffcfffcfff0fff0fc00fc00cc00cc0000300030f0f0f0f0fffcfffcf0f0f0f0ffcfffcf00000000f3f0f3f000000000ccffccffcccccccc,0xfffcfffcffccffccccfcccfccccccccc5550555000000000fffafffaaaaaaaaafffaaaaafffaaaaaccc4ccc4ccc4ccc4ccc8ccc8ccc8ccc8555f555f00000000,0xbb10bb10bb10bb10ee40ee40ee40ee4005005550050055502a2a2a2a2a2a2a2aa0a0a0a0f0f0f0f03f3f3f3f00000000f5f5f5f5000000000a0a0a0a00000000,0x3130313031303130aa0caa0caa0caa0cafacafacafacafaceefeeefeeefeeefefafcfafcfafcfafcff03ff00ff03ff00a8aca8aca8aca8acfc50fc50fc50fc50,0xaaa0aaaaaaa0aaaafc00fcfcfc00fcfc00fcfcfc00fcfcfcaaaf0000aaaf00007754775477547754f5f5f0f0f5f5f0f0dddcfffcdddcfffc5454fcfc5454fcfc,0xefeeefeeefeeefeeff110000ff110000f0fef0fef0fef0fecfcfcccccfcfcccc3330fff03330fff0ff330000ff33000055545544555455440c0f0c0c0c0f0c0c,0xfffcffccfffcffcc550455045504550400ae00ae00ae00aef3f2f3f2f3f2f3f2fca8fca8fca8fca8230023002300230000ce00ce00ce00cefefeeeeefefeeeee,0xffdd0000000000000000fffcfffcfffcfff0fff00000fff03333330033333300ffffffccffffffccf0f0c0c0f0f0c0c00f0000000f000000cfcccccccfcccccc,0x77707770333033302230223022302230dc00dc00dc00dc00fefecccc000000004440fff04440fff022cc22cc22cc22cc222e222e222e222efff3000000000000,0x333c333c000c000c777c777c777c777c1144114411441144f0d0f0d0f0d0f0d0f0e0f0e0f0e0f0e0ff30ff3030303030ff5fff5f00000000ff3cff3c00000000,0xfa32fa32fa32fa3200000000fffcfffc22f222f222f222f2ddc0ddc0ddc0ddc0b8b8b8b8b8b8b8b8333ccccc333ccccc888c888ccccccccc333c333cfffcfffc,0xba30ba30ba30ba30eecceeccccccccccc8c0c8c0c8c0c8c0040c040cccccccccfefcfefc00000000fefc0000fefc0000fa50fa50fa50fa50c8c80000c8c80000,0xf00cf00cf00cf00cfffc0000fcfc000000f0000000f0000000fc00fc0000000000a000a000a000a00ffc0ffc0ffc0ffcfefefefe00000000aa88aa8800000000,0xfcf0fcf0fff0fff00f030f0300000000a0a8a0a8a0a8a0a800220022aaaaaaaaf0c0f0c0ffccffcca0a2a0a2a0a2a0a2a2a0a2a0a2a0a2a0aa20aa20aa20aa20,0xf5f5f5f5f0f0f0f0cc88cc88cc88cc88a0a0a0a0000000002200220022002200202020202020202077777777000000000030003030303030fcf0fcf0f0f0f0f0,0xa0a0a0aaaaaaaaaf0f3f0f300000000aa0aaa0aaa0aaa0a0aaa0aaa0aaa0aaa8a8a8a8a8a8a8a8a0cfc0cfc0cfc0cfcccffccff000000003300330000000000,0xac00ac00ac00acfefe0404fefe04040504fffc0504fffcfe10fe10fe10fe105750575057505750feaafeaafeaafeaaeaeaeaeaeaeaeaea0c0c0c0c00000000,0xfcf0ccc0fcf0ccc0fafe0000fafe0000fafb0000fafb0000f0fcfcfcf0fcfcfcaaac888caaac888c00fcfffc00fcfffceeefcccceeefccccfe54fe54fe54fe54,0xfaf00000faf0fafe00ccfafe00cc44f444f444f444f4aabaaabaaabaaabaee0eee0eee0eee0e1f0c1f0c1f0c1f0cf1f0f1f0f1f0f1f0ff0eff0eff0eff0e,0xceccceccceccceccfffcf0f0fffcf0f045404540454045400300ff000300ff00fffafff0fffafff055fa55fa55fa55faffeeccccffeeccccaafcaafcaafcaafc,0xfffefffefffefffe0f00fff00f00fff0f8faf8faf8faf8fabbbf0000bbbf0000f4f0f4f0f4f0f4f0f3f0fff0f3f0fff05150555051505550fffc00ccfffc00cc,0xf040f040f040f04ffeeeeeeffeeeeeeffaaaaaaffaaaaaaafafaaaaafafaaaae0eee0eee0eee0eefeeefeeefeeefeee10f010f010f010f0000e000e000e000e,0x540054005400540ace0ace0ace0acefdccfdccfdccfdccccfeccfeccfeccfefeccfeccfeccfeccfbfafbfafbfafbfa4f444f444f444f44faaafaaafaaafaaa,0xa080a080a080a085510551055105510fcfffcfcfcfffcfc5540554055405540ddddccccddddccccffaaff00ffaaff00ffeeffccffeeffcc0302030203020302,0xeeee0000eeee00004455444444554444f0fff0f0f0fff0f0544454445444544450545054505450540a020a020a020a020a0e0a0e0a0e0a0eafaeafaeafaeafae,0x545ccccc545cccccc8cc000cc8cc000c0000cccc0000cccc000000cc000000cccccccc00cccccc00aaaa8888aaaa888800330000003300001111000011110000,0xccccfffcfffcfffcfffccccc000c000c888c000c888c000cfff0333033303330555cdddc555cdddc666c666c666c666cfffc00cc00cc00ccfefccccc040ccccc,0xfbf03330fbf03330fef0ccc0fef0ccc06664666466646664ddd8ddd8ddd8ddd888b888b888b888b8f6f0f6f0f6f0f6f0f6f6f6f6f6f6f6f6cccc000c000c000c,0x54fc54fc44cc44ccbe3cbe3cbe3cbe3c143c143c143c143c54fc54fcfcfcfcfcfafcfafc00cc00ccfefcfefc44cc44cc23dc23dc23dc23dcfefecccccccccccc,0xcfcfc000cfcfccfcccfcc03000300ff54ff5400000000fefe00000000000054fc54fc00fc00fc00aa00aafffafffaff57ff570000000000a000a0fff0fff0,0x555c555c444c444cdddedddedddedddefffcfffc33303330000cffcc000cffccaa880000aa880000cc22cc22cc22cc22fffc0c0cfffc0c0c02aa02aaaaaaaaaa,0xf0fcf0fcccccccccff0cff0c000c000cf0fcf0fc000c000caaa20000aaa200000f0c0f0cfffcfffcaaacaaac888c888c00000000fff50000fffa000000000000,0xfef0fef000000000fef00000fef00000ece0ece0ece0ece088f888f888f888f88f888f888f888f8877707770fff0fff000fc00fccccccccc00000000fffccccc,0x80cc80cc80cc80ccbbbb000000000000b3b0b3b0b3b0b3b02f222f222f222f22ddd0ddd0fff0fff020fc20fc20fc20fc2f0c2f0c2f0c2f0c00f200f200f200f2,0x505c505c505c505cb3a0b3a0b3a0b3a0ececececccccccccffecffecececececefecefecefecefec1300130013001300ff13ff1300000000ec00ec00ec00ec00,0xbf33bf3300000000cececececccccccc3232000032320000fbfb333300000000323a323a323a323afa32fa32000000005f4c5f4c4c4c4c4cdfdcdfdcdfdcdfdc,0x33aa33aa33aa33aaa800a800a800a800eac0eac0eac0eac0faf00000ffff000000000000faf0000050500000505000001030103010301030e0c0e0c0e0c0e0c0,0xa8a8a8a888888888a8a8a8a80000000000a800a800a800a8cceecceecccccccc0c8c0c8c0c8c0c8c3032303230323032fcecfcecfcecfcecccaaccaaccaaccaa,0x2aa02aa02aa02aacfcccfcc0f000f0082828282828282822828282828282828faf00000fff000003311331133003300ffa0ffa0fff0fff0ececececfcfcfcfc,0xf330f330f330f3305d005d005d005d00ae00ae00ae00ae00ffcfffcfcccccccc3330333033003300fc00fc00fcfcfcfc03ff03ff00000000fc00fc0000000000,0xcf00cf00cc00cc00fffc0000ffcc0000554c554c554c554cccfcccfc00f000f0faf8faf800000000faf80000faf800000c0f0c0f0c0c0c0caeacaeacaeacaeac,0xfffcfffc00cc00cc0fcf0fcf00cc00ccaaecaaecaaecaaecfaf2faf200000000faf20000faf2000050d050d050d050d0a0e0a0e0a0e0a0e03330333030303030,0x30003003300330020222022202220228a888a888a888a88a8aaa8aaa8aaa8aa3030303033303330cccacccacccaccca333a333a333a333affc0ffc0fff0fff0,0xa000a000a000a001313131300000000ecececec0000000022ee22ee22ee22eebb88bb88bb88bb888888888800000000f8f0f8f0f8f0f8f0aaa8aaa8a8a8a8a8,0xfffcfffcff00ff00ffc0ffc00000000033ff33ff000000003311331100000000f3a2f3a2f3a2f3a2050f050f000000001133113300000000eecceecc00000000,0xf3f0f3f00000000cf0fcf0f00000000030f030f00000000f3f30000ffff0000a2a2a2a2aaaaaaaaff0cff0c00000000ffa2ffa2ffa2ffa2ff03ff03ff00ff00,0x33033303000000000333033300000000ff33ff33ff00ff00c0c0c0c0f0f0f0f088888888aaaaaaaaf0fcf0fc00000000f0f3f0f3f0f0f0f00f0c0f0c00000000,0xfafe000cfafe000cfefe000efefe000e00cc00cc00000000fcccfcccffccffccffc0ffc0ffccffccccfcccfc00000000fcccfccc000000003033303300000000,0xfefe4444fefe444411ee11ee11ee11ee1e1e1e1e1e1e1e1e4466446644664466fe30fe30fe30fe304646464646464646bbbcbbbcbbbcbbbcb8bcb8bcb8bcb8bc,0x50c050c050c050c11301130113011305350535053505350ffacffacffacffacfd0cfd0cfd0cfd0c0500fffa0500fffa44744474447444744744474447444744,0x31303330313033300d0c0f0c0d0c0f0cfdfcfffcfdfcfffc333233303332333005040f0c05040f0c55ee55ee55ee55eeddfcddfcddfcddfcf5fcf5fcf5fcf5fc,0x5754575457545754bbba3330bbba3330fffa5550fffa5550ffee5544ffee5544f5f4fffcf5f4fffcaafe00fcaafe00fcfefe5454fefe5454a8fc00fca8fc00fc,0x55545550555455507750775077507750aa8caa8caa8caa8c0000faf80000faf8eeceeeceeeceeeceaaab0000aaab000002fe02fe02fe02fefe0efe0efe0efe0e,0xeee0eee0eee0eeeffff00eeffff00eeef00ef00ef00ef00cfc0ccc0cfc0ccc0fff05550fff055505050555050505550fafff0f0fafff0f00550055005500550,0xfffa0000fffaf444f444f444f4440b000b000b000b0000f400f400f400f4ee00eeeeee00eeeeeeffeeeeeeffeeee00eeeeee00eeeeee0e0eeeee0e0eeeee,0x80c080c080c080c2030203020302030ccddccccccddcccccfcecfcecfcecfceffbaffbaffbaffbaffaeffaeffaeffaeffeaffeaffeaffeaffceffceffceffce,0xee00cc00ee00cc0e0e0c0c0e0e0c0c753075307530753001000100010001005400540054005400d5c0d5c0d5c0d5c0eeffcccceeffccccddccccccddcccccc,0xfffcff00fffcff00abaaabaaabaaabaaff030000ff030000aa88ffccaa88ffccfaf0fff0faf0fff0eeccffcceeccffcc00dd00cc00dd00ccddccffccddccffcc,0xfcffccccfcffcccccccf0000cccf0000fffcfff0fffcfff0f0c0ffccf0c0ffcc0f0cffcc0f0cffcc0f0c00000f0c00000000ff300000ff30baba0000baba0000,0xafaf0000afaf0000f5f50000f5f5000005050000050500005f5f00005f5f0000dddd0000dddd0000fcccffccfcccffcc00cf00cc00cf00cccfccffcccfccffcc,0xff55ff00ff55ff00aaff0000aaff000055000000550000000055000000550000ffaa0000ffaa00000050005000500050004400440044004455ff000055ff0000,0xff0f0000ff0f00000fff00000fff00003300ff003300ff00ffccff00ffccff00eeeeaaaaeeeeaaaaccff0000ccff00003300000033000000cfcf0000cfcf0000,0xaaffaaaaaaffaaaaf000ff00f000ff00ff0fff00ff0fff000f00ff000f00ff00fff0ff00fff0ff000c0ccccc0c0cccccfafaaaaafafaaaaaf0ff0000f0ff0000,0xaaac000c888c000cff50fff0ff50fff0fff0ccc04440ccc05550ccc04440ccc0ff00ffccff00ffccffff00ccffff00cc0000ffcc0000ffcc333333cc333333cc,0xf0f6f0f6f0f6f0f60f060f060f060f06ff06ff06ff06ff0600f600f600f600f69966996699669966033c033c033c033ccf3ccf3ccf3ccf3cff00fff0fff0fff0,0xd3d0d3d0d3d0d3d02f2c2f2c2f2c2f2c9998999899989998bbb8bbb800000000bbb80000bbb80000f9f0f9f0f9f0f9f0ff99ff9900000000ff990000ff990000,0x134c134c134c134cb3ecb3ecb3ecb3eca4a4ececa4a4ecec5e5e4c4c5e5e4c4c13ec13ec13ec13ecdd30dd30dd30dd3022fc22fc22fc22fcb9b0b9b0b9b0b9b0,0x5f0fff005f0fff0fbfa3330fbfa3330fefaccc0fefaccc0dcdedcdedcdedcdefafe00cc00cc00ccc832c832c832c83232c832c832c832c80404fcfc0404fcfc,0x1e3c1e3c1e3c1e3c3e3c3e3c3e3c3e3c339c339c339c339c33dc33dc33dc33dc31c431c431c431c43bce3bce3bce3bce3636cccc3636cccccdccfffccdccfffc,0xd700d700d700d700ff28ff28ff28ff28d7c0d7c0d7c0d7c03c143c143c143c143cbe3cbe3cbe3cbebb30bb30000000000000faf0faf0faf0363c363c363c363c,0xd070d070d070d070f2f8f2f8f2f8f2f8dc70dc70dc70dc703f3c3f3c0c0c0c0c303c303cfcfcfcfc00300030fcfcfcfc7d007d007d007d00ff82ff82ff82ff82,0xcc00ccfffc00cc22ec22ec22ec22ec70d070d070d070d0f8f2f8f2f8f2f8f2e0b0e0b0e0b0e0b0f1f4f1f4f1f4f1f40b0e0b0e0b0e0b0eb0e0b0e0b0e0b0e0,0x333c333c0000000088828882888288822228222822282228aaaceeecaaaceeec555c444c555c444cfffcfffc444c444c888488848884888433303330cccccccc,0xcfffc000cfffcaaacfffcaaacfffcfff00000ccc000005550555044404440aaa0aaa0888088808880ccc08880ccc0ddd0ccc0ddd0ccc0ccc3ccc300000000,0xbbba00000000000022203330222033307770333077703330000a000abbbabbba000c000cfffc000c555c000c555c000c222c222c222c222cfffcfffc000cfffc,0xfff80000fff8000003fc03fc33cc33cc6566656665666566000cccccfffcccccaaacccccaaaccccc000cccccfffcfffcfffcfffc000ccccc000c000cfffccccc,0x99009900990099000066006600660066ff66ff66ff66ff66660066006600660006060606060606068f8c8f8c8f8c8f8cff70ff7000000000fff8fff800000000,0xfff1fff100000000fff10000fff10000f3e0f3e0f3e0f3e0e0ece0ece0ece0ec11cc11cc11cc11ccee0cee0cee0cee0c1c1c1c1c1c1c1c1c8b888b888b888b88,0xd0dcd0dcd0dcd0dc2c2c2c2c2c2c2c2c02ce02ce02ce02cef2f20000ffff0000fff2fff200000000fff20000fff2000020ec20ec20ec20ecffddffddcccccccc,0xdd10dd10dd10dd107676767676767676fd30fd30fd30fd300c2e0c2e0c2e0c2e2e0c2e0c2e0c2e0cffd0ffd000000000ffd00000ffd00000f3d0f3d0f3d0f3d0,0xfbf00000fbf000004f4c4f4c4f4c4f4cffb0ffb000000000ffb00000ffb00000fff4fff400000000fff40000fff4000077727772777277727766776677667766,0xa0eca0ec00cc00cc5f4c5f4cffccffcc5f0c5f0c5f0c5f0ca0fca0fca0fca0fcffecffeccccccccc00ec00ececececec44fc44fc44fc44fcfbf0fbf000000000,0xfe0cfe0cfe0cfe0c04fc04fc04fc04fca0eca0ececececec1310131013101310a0aca0aca0aca0ac5f5c5f5c5f5c5f5c5a505a505a505a505a5a00005a5a0000,0x505a505a505a505ac8cac8cac8cac8ca000400cc000400ccfffeffccfffeffcc3f323f323f323f32ff32ff3200000000cfc8cfc8cfc8cfc83730373037303730,0xcc04cccccc04ccccccfeccccccfeccccfffaff000000000004cccccc04ccccccfeccccccfeccccccc4c4ccccc4c4cccccececccccececcccf8f8f0f0f8f8f0f0,0xafccafccafccafcc50cc50cc50cc50ccff73ff7300000000ff31ff31000000000404ccccccccccccfaff00ff00000000c8cc00ccc8cc00cccdccffcccdccffcc,0xfefcfefcfcfcfcfc5cfc5cfc5cfc5cfcac0cac0cac0cac0cfbf3fbf300000000fbf30000fbf300000e0c0e0ceecceeccfefcfefceecceecceefceefceefceefc,0x3370337033703370f0ecf0ecf0ecf0ec0f4c0f4c0f4c0f4cae0cae0ceecceeccbb30bb30bb30bb30ba30ba3000000000550c550c550c550cae0cae0c0c0c0c0c,0xf0dcf0dcf0dcf0dc0f8c0f8c0f8c0f8cccf4ccf4ccf4ccf433b033b033b033b0cc0ecc0ecc0ecc0ecce0cce0cce0cce0cc8acc8acc8acc8accd0ccd0ccd0ccd0,0x888a888a0000000022202220000000005c0c5c0c5c0c5c0ccc54cc54cc54cc5433ba33ba33ba33baff5dff5d000000000c8c0c8ccccccccc33bb0000ffff0000,0x2f202f202f202f2c2c2c2c2c2c2c2c2c0fcc0fcc0fcc0fc22202220333033307775777533303330ae0cae0cff0cff0ca0eca0ecf0fcf0fc5f4c5f4c0f0c0f0c,0xfffc0000ffff00000cfc0cfc00fc00fc03f303f300f000f0000c000cfcfcfcfc3c0c3c0c3c0c3c0c03cc03cc03cc03cc0c3c0c3c0c3c0c3cdc54dc54dc54dc54,0x33303330ff30ff30fc0cfc0cff0cff0cfffcfffc0c0c0c0c00a200a2aaaaaaaaff51ff5100000000fc0cfc0c0c0c0c0c00a800a8aaaaaaaa2232223222322232,0x33ee33ee33ee33eefefafefa00000000fefa0000fefa0000303f303f30303030303a303a303a303abab0bab0bab0bab0cfc0cfc00000000030cc30cc30cc30cc,0xfffc0000fff00000f2f20000fafa0000f3f00000ffff000033303330f3f0f3f02322232223222322000c000cffccffccccfcccfc0030003000000000ffdd0000,0x7775777500000000dddfdddf00000000fff0fff03330333000000000fff300005551000055510000000c000cfffcfffcfff0fff0ccc0ccc0f3f00000fff00000,0xc0ccccccc0ccccccffffffff000cccccfcf0f0f0fcf0f0f03f303f30333033300030003033303330f3f0f3f03330333022202220aaaaaaaa888a888aaaaaaaaa,0xbabb0000babb0000cc0ccc0cccccccccc0ccc0ccccccccccff50ff50ff00ff00444c444ccccccccceeeceeeccccccccccc0ccccccc0cccccccfcccccccfccccc,0xf00ff00fff00ff00cfc0cfc0ccccccccc0cfc0cfccccccccc3c3c3c3ccccccccaaa8aaa8aa88aa88cfc0cfc0cfcccfccc0cfc0cfc0ccc0ccbabbbabb00000000,0xff08ff08ff08ff080707070700000000f8f8f8f80000000000f800f800f800f8ff80ff80ff80ff80faf00000fafa00005554555454545454ffdd0000dddd0000,0xf8f8f8f8f0f0f0f0ff77ff7700000000f0f8f0f8f0f8f0f80077007700000000ff88ff88000000000f080f080f080f0870f070f070f070f08f8f8f8f00000000,0xff20ff20ff20ff20ee22ee22ee22ee22e2e2e2e2e2e2e2e2ff88ff88888888888f8f8f8f88888888f8f8f8f888888888f888f888f888f888ff88ff88ff00ff00,0xf2f2f2f2f0f0f0f000dd00dd00000000ff22ff22000000000f020f020f020f02d0f0d0f0d0f0d0f02f2f2f2f000000000d0d0d0d00000000f2f2f2f200000000,0xbb000000bb0000000b0b00000b0b0000ffb0ffb0ffb0ffb0ff22ff22222222222f2f2f2f22222222f2f2f2f222222222f222f222f222f222ff22ff22ff00ff00,0xeca0eca0eca0eca0ffa0ffa0ff00ff00ccecccecccecccec005f005f00000000ffa0ffa000000000eccceccceccceccc004c004c004c004c00bb000000bb0000,0x32fa32fa32fa32facd00cd00cd00cd000032003200320032ffc8ffc8ffc8ffc8ffa0ffa0a0a0a0a0ececececa0a0a0a0a020a020a020a020a080a080a080a080,0xff0aff0a000000003302330233023302ffc4ffc4ffc4ffc4cececece000000000500ff000500ff00fffaff00fffaff000a0a00000a0a0000c8fac8fac8fac8fa,0xf0aaf0aaf0aaf0aafcf8fcf8fcf8fcf8faf0faf0aa00aa00eecceeccaa00aa00a200a200a200a20050f050f0f0f0f0f0ff8cff8cff8cff8cff0aff0aff00ff00,0xa200a200a200a2c0eac0eac0eac0eacc44cc4400000000f0faf0faf0f0f0f00faf0faf00000000f0faf0fa00000000cceeccee00000000c0e0c0e0c0e0c0e0,0xff88ff88ffccffccf8f8f8f8fcfcfcfc00dd00dd00cc00cc0d0d0d0d0c0c0c0c0faf0faf00aa00aaf0faf0fa00aa00aacceeccee00aa00aa30ba30ba30ba30ba,0xff3fff3f00000000003f003f00000000aa80aa80aa80aa80aa88aa88ffccffcca8a8a8a8fcfcfcfc50f050f000f000f0eecceeccffccffcc0f050f050f000f00,0xa8a8a8a8aaaaaaaa02020202aaaaaaaafcfffcff000000000003000300000000fdfdfdfd000000005757575700000000ffc0ffc0c0c0c0c0ffc0ffc0ff00ff00,0xffcfffcfff00ff00ff30ff30ff00ff0000cf00cf000000008aaa8aaa8aaa8aaaff0cff0cff00ff0008aa08aa08aa08aa00f300f300000000fc00fc00ff00ff00,0x5577557700000000cf0fcf0fcc00cc00fcf0fcf0cc00cc0033ff0000ffff000030f030f0f0f0f0f022aa22aaaaaaaaaa020a020a020a020af2faf2faf2faf2fa,0xfcf0fcf000000000a8a0a8a0a8a0a8af0c0f0c0f0f0f0f0aa88aa88aaaaaaaaffcfffcfffccffccaa8aaa8aaa8aaa8af0c0f0c0000000000a2a0a2a0a2a0a2a,0xf3f0f3f033003300f3f0f3f0f0f0f0f03f0f3f0f000000000c0f0c0f00000000f030f030000000005511551100000000aa22aa2200000000f0fcf0fcf0f0f0f0,0xff88ff88ffaaffaaf8f8f8f8fafafafafcccfcccf000f0000f0c0f0c0f000f0000fc00fc00f000f0ff22ff22ffaaffaaf2f2f2f2fafafafa3f0f3f0f33003300,0x333f333f00000000fcccfccccccccccc0aaa0aaaaaaaaaaa0222022202220222a888a888a888a88830f030f000f000f00f030f030f000f0000f300f300f000f0,0xf0faf0fafafafafacceecceeeeeeeeee3303330333003300ffa0ffa0ffaaffaaececececeeeeeeee0202020222222222eceeeceeeceeecee2202220222022202,0x8080808080808080fcccfcccfcfcfcfc3033303330303030fcf0fcf0fcfcfcfcfaf0faf0fafafafaeecceecceeeeeeee0022002222222222aa88aa8888888888,0xc0c0c0c00000000000c000c000c000c0c000c000c000c000c4c4c4c4c4c4c4c4a000a000a000a000008800880088008888008800880088000808080808080808,0xf0fff0fff0f0f0f0cc00cc00ccccccccf000f00000000000cc00cc00ff00ff00f3f3f3f3f0f0f0f0cc00cc000000000030003000300030000c000c000c000c00,0xf000f000f0f0f0f0]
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
def s0_d_2:=s0s 15 [0x51323a0025c25c85931ac825528628371033602ccb221026203240688741199]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
def s0_d_3:=s0s 12 [0x14098021a032012a170a8260541008cf]
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
def s0_d_4:=s0s 1 [63]
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 rfl (by decide+kernel)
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
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl (by decide+kernel)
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
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 3 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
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
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (12,6)) else (11,5)) else (bif bt v 4 then (8,5) else (1,5))) else (bif bt v 3 then (65537,4) else (2,4))) else (bif bt v 2 then (65544,3) else (65541,3))) else (0,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 2 [0x7140a90a3e]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 11 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 7 [0x509c45ec45954c9c500a4a3780010a3f1]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 3 11 [0x1f7d]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 7 [0x380052742850e2124a4b600133]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 19 11 [0x3e72f0346c8af644b2d]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 5 [0x180007c11bb8020df]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 31 11 [0xcee18f51bb6fe384871c63]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 7 11 [0x2ad4]) s3_cfg s3_l_5 rfl (by decide+kernel)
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
theorem s4_l_5:LevelN true s4_T 5 s4_d_5:=levelStep_fast (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 4) rfl (by decide+kernel)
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
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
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
theorem s6_l_2:LevelN true s6_T 2 s6_d_2:=levelStep_fast (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 1) rfl (by decide+kernel)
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
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 3 [0x50db2151f]
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nx:=[]) (s7h 2 7 [0x93]) s7_cfg (LevelN_nil true s7_T 3) rfl (by decide+kernel)
def s7_x_4:=toC256 s7_d_4
def s7_d_5:=s7s 1 [0x7f]
theorem s7_l_5:LevelN true s7_T 5 s7_d_5:=levelStep_fast (nx:=s7_x_4) (s7h 7 7 [0x911]) s7_cfg s7_l_4 rfl (by decide+kernel)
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
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl (by decide+kernel)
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
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 4 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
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
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [0x7f]
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nx:=[]) (s10h 4 6 [36]) s10_cfg (LevelN_nil true s10_T 4) rfl (by decide+kernel)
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
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (509,12) else (493,12)) else (bif bt v 11 then (484,12) else (412,12))) else (bif bt v 10 then (876,11) else (866,11))) else (bif bt v 9 then (bif bt v 10 then (690,11) else (518,11)) else (bif bt v 10 then (390,11) else (187,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (154,11) else (151,11)) else (bif bt v 10 then (123,11) else (118,11))) else (bif bt v 9 then (bif bt v 10 then (117,11) else (115,11)) else (bif bt v 10 then (109,11) else (100,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (94,11) else (88,11)) else (bif bt v 10 then (65,11) else (39,11))) else (bif bt v 9 then (bif bt v 10 then (37,11) else (31,11)) else (875,10))) else (bif bt v 8 then (bif bt v 9 then (694,10) else (174,10)) else (bif bt v 9 then (80,10) else (67,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (43,10) else (35,10)) else (bif bt v 9 then (33,10) else (29,10))) else (bif bt v 8 then (bif bt v 9 then (27,10) else (26,10)) else (bif bt v 9 then (24,10) else (18,10)))) else (bif bt v 7 then (bif bt v 8 then (360,9) else (313,9)) else (bif bt v 8 then (90,9) else (81,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (63,9) else (30,9)) else (bif bt v 8 then (28,9) else (25,9))) else (bif bt v 7 then (bif bt v 8 then (23,9) else (22,9)) else (21,8))) else (bif bt v 6 then (bif bt v 7 then (20,8) else (19,8)) else (bif bt v 7 then (15,8) else (7,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (4,8) else (3,8)) else (65540,7)) else (bif bt v 6 then (65538,7) else (17,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (14,7)) else (bif bt v 6 then (11,7) else (5,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65539,6) else (13,6)) else (bif bt v 5 then (12,6) else (10,6))) else (bif bt v 4 then (bif bt v 5 then (9,6) else (6,6)) else (65544,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (8,5)) else (65543,4)) else (bif bt v 3 then (65542,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def s11s:=Packed.states g_in5 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 7 [0x3735815a1a628f95380401b9a5d9f0142b434d904684cc415c092182147d1]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 56 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
def s11_x_3:=toC256 s11_d_3
abbrev s11L4:=LevelN true s11_T 4
theorem s11g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 3 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_3 Wp hs=true):s11L4 Wp:=levelStep_fast (nx:=s11_x_3) hs s11_cfg s11_l_3 rfl h
def s11d4_0:=s11s 64 [0x67b0f24ca7115921805130d31688214b886f9c456f8125f9f1186131147c54c7d021b0b51411a7c1a21e7d2ca8c6a07da6af843d9287da018b3e625be21e93bc6a2e2c2a389eb2a537416500b3293f040a5d88e43096a89846b81903510425a28f8111b627ce98c050387d420902cb9f18800b569443e826a24a95be0497a7e3,0x41567c0875cd2710d81410f98bc7a2ed06cd9559b15c03465606c46a49a0c3e13003feca87da6a118498a807cd0fa28a1ff43a7dad18759d25c585403c343e0e363b16ab360f9c31c034a07c546bc890c523a14a1be8e491f5cc3e621be4b1]
set_option maxHeartbeats 0 in
theorem s11l4_0:s11L4 s11d4_0:=s11g4 (s11h 7 56 [0x762344d]) (by decide+kernel)
def s11d4_1:=s11s 64 [0x430827088022348295b10caa8208ac690a08d3e344d42f0a5a09c4009e9c3e071b514c6211c1870c038a27eaa820c1147cc44645582342822710ad0d054a11830e300e50d72d43ed808528038503e310851410f84a48ad3e133706b3ec4c11054a37c0875cf90c4cc415434915c13358af850829f908eb9a62666a821420a7f1,0x5a314c26186cb0f22c375662176d06747733138e5208d705149702b5c38e5274211ae0608e4793150c31c44235c0cf9c001337057c11c84235a0d968314eb911576548945258860]
set_option maxHeartbeats 0 in
theorem s11l4_1:s11L4 s11d4_1:=s11g4 (s11h 9 57 [0x3df0e8fbfd85b71]) (by decide+kernel)
def s11d4_2:=s11s 49 [0x21a6d004bb6415a372e1434c2362b4a96899a9a118498a807c5c27e0a7de11988635491c5043e625421b28793149cc026746a40364764f94933a723b2d487d8a5c429449d391b74d42dc236298e2935377d896913a7213541f4889d4dd8814ead9026a84e19d100086bcf8c6404387c4618a7d49900b063db1377626282147e5,0xf94e0015a1a6b5e9c193483d0ad0d3087e06b5a3669005abd87c16a452aa1969d074dcc6e59140056b813e54e]
set_option maxHeartbeats 0 in
theorem s11l4_2:s11L4 s11d4_2:=s11g4 (s11h 22 58 [0x1eb1f43a5d07ac31eb087458520bf7cb]) (by decide+kernel)
def s11_d_4:=(s11d4_0++(s11d4_1++s11d4_2))
theorem s11_l_4:s11L4 s11_d_4:=(LA s11l4_0 (LA s11l4_1 s11l4_2))
def s11_x_4:=toC256 s11_d_4
abbrev s11L5:=LevelN true s11_T 5
theorem s11g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 4 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_4 Wp hs=true):s11L5 Wp:=levelStep_fast (nx:=s11_x_4) hs s11_cfg s11_l_4 rfl h
def s11d5_0:=s11s 64 [0x2d4fd19f3a7621ec37b04ccce309279a0d000975e20903ca9f7237a3f5b34dc0061ace08de5372457800b569c43d16c4770539b3249d8838cac12c56601036a16a9e8840ae415011b3e6a3765d9c61240c8f99a5e95e24ad58268c42d6f813002c36624a811dae0c359c004ca3738c24b901f330a342a54f4a8d9e00163147f5,0x14ebc9275bddb038aac03059559846b819c99c729207461b2a0025aacdd85340882f10080e1f2b0425a8ec932b000830cfc8c932b0008]
set_option maxHeartbeats 0 in
theorem s11l5_0:s11L5 s11d5_0:=s11g5 (s11h 68 56 [0x347a1fdbf6eb44bac278db46d168b4b0eb4535a1d168b476a6d0e8f46c3a310747a3442c042b8d1b6a409a2]) (by decide+kernel)
def s11d5_1:=s11s 64 [0x666b72a11b19c920af4902c507ccd6dc84264a3b008161f330d9412d1ec420147ce56212e08ec30cc8162416a54ea16fa840b0b56b6a9dac612670572186e05a84dae91081e64f9c85aac45e21004d9f1c800b569c43ca2dde5c3f10516b0b52bc45a65601b510492ce583007865644ece46d9279a05880d940a51ec920d87f9,0x1f8b04f597161614db4e28c0026481f3513d4e94d97a132f5a03b800990c33e9d6643f0016ab384c887a3cd81bd84ca6e585850186af0999c8dd43007c]
set_option maxHeartbeats 0 in
theorem s11l5_1:s11L5 s11d5_1:=s11g5 (s11h 58 68 [0xef41d43d143d422b0e8f7ba3bd1062c3a20466aebbd5f5343a2106db1a90336841d1]) (by decide+kernel)
def s11d5_2:=s11s 64 [0x846a060d9404690968be1821d408d60640ad9212d47611ac0c819d12d4f4920147ce43653d248081f390897a0941867c56002358f086f78002d451f2d3e94b8c6a07dadc62d6a7d25f10f18b5ebce85e7d2cb87d9e621e8062cf8d4005ab4e21e54e8dc49502d65be16a97ca11b4ecfc504f45853fb07b293b08d5000c1327d7,0xf00074b3af000ef8a3e5a7ee6468f400eeae3e4f293b0019977429400836af9df098a0fd57237014151f35147d1db048089b8014da9c4241a28dc63cfcd24128c84f9c]
set_option maxHeartbeats 0 in
theorem s11l5_2:s11L5 s11d5_2:=s11g5 (s11h 78 74 [0x1a5e9a17a2f483ad2f113517db520fc3a39b43ffd66b7ec1191b68d03e34151f8ef43d77a2d2174508c480e8b6bd03a23d10a]) (by decide+kernel)
def s11d5_3:=s11s 64 [0xc98bc88265476482bd99883eb4f3316283e66216ed1d8058acc54c5e4406fa013d0a3be4cdac6cf63029e63724ca3d929870f9582265476c0e2958672671a0149d1b70a7084c6e20837d39809870f95823d86fb24dc6ed3b38c24c959892b560a634697e57885adf02987d9a5f87e02c36624b3176f3e1f0df2dce3092e987f3,0x1a25704b821f33688e805ccd4134a07c75fc85984daf5a2430087c92b6195d14a244180014b30f9c954a7c3657a193e497628837c827af469de]
set_option maxHeartbeats 0 in
theorem s11l5_3:s11L5 s11d5_3:=s11g5 (s11h 93 84 [0x2dec4b143bf0eace3a2d7d66da9bdfb609a29e9763a90212e87443a0a0ec7c45d187447b9c52c88e57bfd8d2f1f7c3ad6887442c2b81d06a14cd69bf130d]) (by decide+kernel)
def s11d5_4:=s11s 64 [0x1418aba8037d44e0c546e00fe557684f803ed5c7c9c58467516741a13eb8585538ce98004cb43e172cc116971f13804cabb417fc2ce006fd5a913b392e65caad06c47724f3089bec6053aea49ceeee71848675438c24b9a1f1704291a9660859ce3095050e3092e0973e6a71093447c3c56e7de84063d8294d9922dc02e387e7,0x3fe8085f688eae5d4034147c3a33a6bae9c6467daade83fa94b821e3e6600fed37f84d1623e48b8d1b885da8f99802ab46e217043e33]
set_option maxHeartbeats 0 in
theorem s11l5_4:s11L5 s11d5_4:=s11g5 (s11h 40 98 [0x7526890f6ab483a3d0e88747a3d4349d5d8a107f11a3d11ad1]) (by decide+kernel)
def s11d5_5:=s11s 64 [0x20daceb08dc10a0953ed5e9c3f0064a08f93fc4589e10e2124ec00214b3e66e9a3745649ad3d1c1149d7a507d76a3fd3e6af170ffaae003ed1b8ceb1a3023581973001a32f0022376810e95c00d9ab508d6065cc0068ab92808dd76c4ea01a29724312cc235c0cd2e19d69e802e687e55e0080c0461266a01f2e149d28ff9f,0x41583aed9966087c08f93899a74414bd2cb68a502b8ad441583aeb6bf2be0468f8d42358199708c18d98a5]
set_option maxHeartbeats 0 in
theorem s11l5_5:s11L5 s11d5_5:=s11g5 (s11h 86 106 [0x2e9f45a5fda0c07461ea2f1b43a5ffb0b18d6e7f04aeb6ad3464375877a23fc77fa29fc5b21225d0eb7443d187444840a1e974fa3d8865882]) (by decide+kernel)
def s11d5_6:=s11s 64 [0x410f9abd59024cb46ec8b1c3e4e4da83768f52091bb208c022e5b87c0d32087c6a11ac38460c39c00428a3e252456099882b1e3669b12d1331d761e48ac13361d67d8982d3bf1882b049567043aea8c9158266c6882adaf810a3e4a48a420a42663ae87cb122b1ff14e136ad9053922a9f099b2e9829b850b0e30919f02a47e7,0x7ad5dba14bc805cc3ee837210f7c05203ee823d0079abf89e10e2760012e6f013e785047a11ac0ccb8a6106]
set_option maxHeartbeats 0 in
theorem s11l5_6:s11L5 s11d5_6:=s11g5 (s11h 121 121 [0x4340e89023d0b08fed0e96d4087443b9fc6641d1640747abd4da9b593a20e9bf6e91c1ea75fa59763f634fb6f18ebfc74df95b5a3e7b4df8b678997f68f4603ac5d1afe3041ac1d1026d4da6fd9a178cb668f9ed]) (by decide+kernel)
def s11d5_7:=s11s 64 [0xa99a979ad8b6803ff45e4862ab08c246851f5af661f843ccafe2802c54e20d0a3eb5ec42e08fcd6c5e9ff83f08d0018d8dd8d0a6ca00dfd939a14ba8237f46efca00d36ab424f411aa07d95f3bbb80041ae7c9d32022ad5e9938fd31d3710b7ecbbd796e1f70281f6a98e3ff88b13c2dc6fd6a70eef0140a07cd5e00141c27f9,0x453711e8460c53c00a634227c5204d93af8e004fc11f171c3089b8608a4f401c0a6e1369e80041827ccd70cfcd00b623d0810eaac6ccd35]
set_option maxHeartbeats 0 in
theorem s11l5_7:s11L5 s11d5_7:=s11g5 (s11h 105 136 [0xe8c3d0602e87d651c11821d043a3308744ccd6668cc99d96c89060e975a7dec6b162d3e8ab13b1fdaddad342cac03b5bf4b10b118089819860b4dd9a2]) (by decide+kernel)
def s11d5_8:=s11s 64 [0xbe81f6a3423f1b5149e803b9c2d04f562762026db9388493b0079821b5a07c72282354e80b8da8ded04f7e1078ac4dcf2084cf47740c083c425cf9a8dea7a083c451f354011734ec8ac891c3c537d44152113b5080067d37d8437a12e9ea00854a3b00ed5c51487b509b43d08e0c5c601e50429b1f3577700088a4f93dc3837d,0x8eec5e93887e23a29750411e8dc008eb6af87413d009a29b9c37a02d05ebe087bf1f823ba018a5ebde87bb0f723f085b8026f147dabdb8fce21226f42e38ee089]
set_option maxHeartbeats 0 in
theorem s11l5_8:s11L5 s11d5_8:=s11g5 (s11h 40 143 [0x1868763a2f4f68cd10c9343b9a0b119b5b5873c5a2d12f1]) (by decide+kernel)
def s11d5_9:=s11s 64 [0x753e6a657413d24978004b3973d047a00cb411f270a11614bce109e97c914dabdf4c7efa25b89eb2e2c2c29b04900099387c4e2366b89e82a07c74e1c825f62f5f3c3f09714ba8259746e0026425cfb57026501195a7a652711780167a07cd535562370d36cbc0d326b67449c4757af9a3f7cb14bd4d31fbe484daf5f1c3e2bf,0x2720508de70c09ceb1095245e2010a3e3508d60665c528010a07daa6b87e00abda73f75b974a760092da79cb7945d80a0b39c4bc0022af3e4f48af0049608f93ec4f410a1]
set_option maxHeartbeats 0 in
theorem s11l5_9:s11L5 s11d5_9:=s11g5 (s11h 62 60 [0x1bfb7f116bb0096e18b0106b63b6b02579de35a04af34048e4d011f8095e6b3353c16a02cb40c560c35266]) (by decide+kernel)
def s11d5_10:=s11s 64 [0x802036044c2299846b400339590ad4e3949d2846810c762446c0fb56a222d000a55e20880a3e6a4469b852b661957047193846b1e0a924004a5339c6526ac036611ac0c099b38948222f0c314d894b00026d530d3d08d60604cec84f405255ac1b508c18295c806d422810c207ce4814e22f0429b5d8591e9c65239c14e087f3,0x126d5d863b17c09d28c59b50d968014ebb108d60665c22e6287859a8abb2e44ad98e080602354226198b]
set_option maxHeartbeats 0 in
theorem s11l5_10:s11L5 s11d5_10:=s11g5 (s11h 88 152 [0x5e3dd6d26d2f1de8c6d07824bc7df93217dd92e44dbf8f9c94e7b43a5e3d06d2fcfdfda9d62f41defe9d1681d111fd341e8c7f6877b3de029dcfdfcba3d62f1b5ac1d6164d6]) (by decide+kernel)
def s11d5_11:=s11s 64 [0xcacd8562c90c0a138a4e11ae06a4b1c01811c4a80291c3e4e7128dc235c0ce4c525a0015ae8e42b338e5208e8c49db3e4cbec5000a766aec19c99c7290c6c600a7d598a4b02b58566c2b161c652626cb130d837ada86cb0a75b132f6d5f00046b8faaf750ce54525a0015ad941050b1e0054866a71a014972be007c410a087f5,0x6e6cd375a72016cd36da718f6ccddd40131593869092e11ae0604e1]
set_option maxHeartbeats 0 in
theorem s11l5_11:s11L5 s11d5_11:=s11g5 (s11h 122 169 [0xa3a1cec7b78ff22d43ea757b9f7ac83a7742725273a7e4243a0909232351496a691ea9e70e9593f22d68fbed11fbfef897b53c3b58884f697af7c16f7f689f53a6f48c97cf4bfbf8cbce909233efb44bd3f67a9fa78def9f59a5e81a27d689f4633b2fd2fac6d]) (by decide+kernel)
def s11d5_12:=s11s 64 [0x9d396c47c227a362ba920a55e429f627a48ddd17f258a5c89d9c8db041161f332b342b14f489d9c8133a1425eac5d7604572b0f50414e10f8e489d44b9523e3dc24426a97ac69c2357b0c4a90539f5a26a3fa5b13d0426a8bc948a47c9f6094a3da5293582d8cd4952507c9ce21216546e6ead9a6fb101d5a85db9b8006049d3,0x205a7a31e6629029d28f99a04addf5d76b9257ce38b3850909a9c4bc9093a77c8be11626e15a8faabd22747bbc90227a556ba920d96e48]
set_option maxHeartbeats 0 in
theorem s11l5_12:s11L5 s11d5_12:=s11g5 (s11h 47 178 [0x7fe1220fe2e121ff84a031b932031bbb6030fbb6031780c3e031380c5e031380c2e030780c0e030f80c2e03079a0607029adce848558e80bfe1]) (by decide+kernel)
def s11d5_13:=s11s 64 [0x6b5afb69e86c9840a29d3e73390ccd626e81ebd1a309b4742e76220787a21f65972ab21b1589b8a1774f44dd0646123b08d6066542145000a5cb3e6a13e111b8a2c50f9ace1e54dc213f69034b1f0f5cb1dc00a6d67124a3708ad865745308044c7ce6727a0078c51f2df03629bca1bf47608805384f999c5998addc38b40b7d,0x780104db57dd4f4b046b3a2f22913b62f57443e40a113b4e52e8a5aad6fc4fa718f50456eb569f5cf5dae6ac4dce34bd11b0364fb922d0247d69b883fd4ef526e002b561f271271ec405]
set_option maxHeartbeats 0 in
theorem s11l5_13:s11L5 s11d5_13:=s11g5 (s11h 43 153 [0xd2f409accd5565eca031f86183fd5961982f3bfb0f591da661a0b]) (by decide+kernel)
def s11d5_14:=s11s 64 [0xe862e8a1f423094066a1bece4e45b4802ed762118484459c802ed56a1b2ce4765b4800fb7621184882800294444f9c893a6c4091220406866a3d780050889f390d94ec7656b001f6d9bc0029b9087b0a5149e8dba1c7adc2352e11061dc2f5010211214fc2cd42dc235971b742eb2dc23061e6002dd75149ce8e2eaae9a3efbd,0xc5f091089d99a8a4f4217c55d3a44a293d08d40c40681c147c2358188043e74a84344ce9e8618ae90089]
set_option maxHeartbeats 0 in
theorem s11l5_14:s11L5 s11d5_14:=s11g5 (s11h 97 200 [0x3309632db43ad2eb29477f19b4885337df8d6d35a99a9a1d6fbf11ea41758cb7bf10b0bedf7ed88bb725a442b0d11743a903d6d208221b48151fc5d2d87587a1d0e8f46d2f]) (by decide+kernel)
def s11d5_15:=s11s 64 [0x5ad12960dcb0285b508d6065742306d47153923a15ab6921296d4a853d0c318e807e366a11ac0cf9813349a004a5b2be08c5a00235ca8461256af881dd2970aaa00fbd9a903846b000b85808d5078a832ba1aa119c8024766a11ac0cce920d967211ac0c122c7400cfb3509108ce4333a48a759caecaba0175c51f3509108d5f,0x37345a35e970a75fa923af57653abaeb53754f42ed9b98fce199ddc9e9b9b5a9d2c7e566a15a372e15fc434d4012ed9a8a4b02b]
set_option maxHeartbeats 0 in
theorem s11l5_15:s11L5 s11d5_15:=s11g5 (s11h 134 208 [0x12b91a76d5d2be59857c8ebd97cb6983adc5eb0f4fa27d4804160fef8c5e25d61613f0eae91b2f9612ccd6618cb302c46526fd6d8cb21948ccce501d1a4b321693a643a7d1e90945daf4ca183d53aa4b41d1e9f4bc6d5f21f612cc2c24d78c9b12f45e86]) (by decide+kernel)
def s11d5_16:=s11s 58 [0x9baee98e15ac19f2b16bdb339368c2b4c7001a67267c9c63d76bb611370e30d94f4ad4223e24e1569e977add37d101d3d0bb5066dee47615a372d1c0069843e6611a424e863e191f119089d8647401fdb6a186cd0c7c3e016952f08d47ba193d0ad6b44a5400aadb508d2d84fee0c30f9b1191d8420c9f2453e9d900a0c78a7d,0x31e8169ebf90d34e346ad89ebcdc19bae6e1af47ab52c33155c33746bd7a6628fd2]
set_option maxHeartbeats 0 in
theorem s11l5_16:s11L5 s11d5_16:=s11g5 (s11h 89 186 [0xd585ab92d5ace0717179605ff1af2f2c0bee0481dec900747301cfc06ff203a3980dee5981cfcc26e302776778072f279c0dde480e6e032b80e6e039780dbe7781cbc06d7216703939bcfaa580d9e2f2f62f038fa64a65d223]) (by decide+kernel)
def s11_d_5:=((((s11d5_0++s11d5_1)++(s11d5_2++s11d5_3))++((s11d5_4++s11d5_5)++(s11d5_6++s11d5_7)))++(((s11d5_8++s11d5_9)++(s11d5_10++s11d5_11))++((s11d5_12++s11d5_13)++(s11d5_14++(s11d5_15++s11d5_16)))))
theorem s11_l_5:s11L5 s11_d_5:=(LA (LA (LA (LA s11l5_0 s11l5_1) (LA s11l5_2 s11l5_3)) (LA (LA s11l5_4 s11l5_5) (LA s11l5_6 s11l5_7))) (LA (LA (LA s11l5_8 s11l5_9) (LA s11l5_10 s11l5_11)) (LA (LA s11l5_12 s11l5_13) (LA s11l5_14 (LA s11l5_15 s11l5_16)))))
def s11_x_5:=toC256 s11_d_5
abbrev s11L6:=LevelN true s11_T 6
theorem s11g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 5 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_5 Wp hs=true):s11L6 Wp:=levelStep_fast (nx:=s11_x_5) hs s11_cfg s11_l_5 rfl h
def s11d6_0:=s11s 64 [0x50c7f300c0c3605ab02cdbb11b60f3b674140825db938848bf50c0081b741540c3416940b55fbf711b40992fcb304026edd503024012e7cf6e061a5e802a5762d23f0830c345e0103046cb710dd8264d9842a3ef7cbfb0bb684f8040bbae0c340991f88d96e21bb04b901f33780230a3ef5c00146854a3f163772a31f8016377,0x306004ccf08e81050b1e0238c74499498c1bb]
set_option maxHeartbeats 0 in
theorem s11l6_0:s11L6 s11d6_0:=s11g6 (s11h 426 56 [0x411bad476c6a0f89588d2acba096221ac682d331b2bafb136158d1819b89b8cdb174f7c75a26159746df8bd1b711743f1b6a4d0b426080c2b8d7717fb1b1315bf1b45b8234186b361d3de7d3921d0c74d6c2d84d2041bd8ab1bcd0f4615c6b0c279f7b1a983a0c9d6e072ed89e1d6614c305c4f1184171e8858322e9ec3082e3,0x3cfe1f13fe7d95a0fac9ecaeba5a5acc095787cbfe617ffea67e73197fcfe319290fe3174b992e8b14d29275fbf16eacc1330fa7f6ec1d632ccc6c36dbb1d4e36897dce970bcc3e20958d16363063695666dc558d8816d6d8c168560b65631fabc2b8c2fa1269d685eb6db77ebd5ef6e74bb7b07ee98c72de369850d8046e847,0x98773afec5835b0f8f53fd7f0f8db3]) (by decide+kernel)
def s11d6_1:=s11s 64 [0xf0997da03f13d4f8b097e01036e186816abf11b20991e74dcded0208d8fc30d5e2368132591397e45e9ea86003cc109f11b2c6085b09302bd8a1801031b706edfac30dbb0b56aca9d8236c09960f3b76ff2136c1695ec405caf28162382fc30d02d55e2364202653f74136a10172af40206dc2d57e2365b8828ddda3fa02497d,0x13227a9f70264585177c0a6d182fd423f7007]
set_option maxHeartbeats 0 in
theorem s11l6_1:s11L6 s11d6_1:=s11g6 (s11h 422 129 [0x7d34a69ae92903e7e57a0e6a3f4b23d6eb7f108c8d7f15987c63661f18c640d0d83611d33057c91d06c6cc10fe1d0746c75b01b7e0919cd024596c4688c6b31b0bad97444c3aee4de35c4df637d89859cb43c4eb6315f666dd8c074c06b06a6d3366f5f6d30eb7de9fdba31e85d05b426d043e3d0faee2fb41840f8d27d83d8d,0xdacdd2135d778e24c5ef688dda3df58cb61611bbe88232ea7e16ee1fd89aac12c758b7193260d055b5358dc85719b0e976fc912a1da2582dbbc3da2c3727b1bac7a215826d08a3cb464c98360f466daab4366c2807a347dda2667887e9487f62ac1a36d0ee79ff30e9335b0f8f4afe1f1b3726667f0f8db4dccfaddceef4df98,0x1ea0f40fd0bceb4b48ca3898571a36b7536311d316bbc3]) (by decide+kernel)
def s11d6_2:=s11s 64 [0x1b28e0012d4044fc21d8480376e8518020207debf785e51fbfb0b7408b6602a47ec100061abda4ed47ed0c34fa7587ec180103105430d2f4ed4fa75a043791f8b4be84d8fc5a430d0002d55efb88787e010305a42d52f5e347ee21e81030c3f0081b70b52a74fdfad1f796fa04304002368bc216c47e54e2369b84c9f8a09e9f,0x5e709de3f7f729002045b709923f7f7a93f0011ac78003203e7dc00]
set_option maxHeartbeats 0 in
theorem s11l6_2:s11L6 s11d6_2:=s11g6 (s11h 535 183 [0x195cd8193c0c064732ec4c271cb6063f080c2ecea4c3fd496d60637034426c0c5e600307b7a006270187cd80bfd8060f6f44dd696f6303036c06171efeb2d640c2e030791c8017fd7dec49a1684c02ff800c0e1aee2ff6309817fd6fda925b02fbbb1845d68137bda38986336d87723a620c935b44fbb5817bc9de08342d162,0x8035b80cde49d681abd36467717c0d4e193f765eb6069f4e9697afb10d05d95f656c2147ebbd237686c7c2b8c0c301a5cefc6aef31d81845b204219080e9b71c4c2b8d180d1e409d768cd2969615f6018dc9b6e16368136c040a982587723b7630abed9b883a15621bb1b600d0e62b0033fb0caf9c520677019bc0199cc0065f,0x99fc3e57d9581c1c06f726068703981b7d1e40d8e1761667480dfe037781840dce036ba3c81afc83935a6421212681c1c06ff3d98fed03539bec6ed02177fa12dc6c0dee0377ab0480367a5c806b7360697019fc01f1b981b9c0d6c3ee24a481b7c06d7673e4dcbd9036780d5e034f8770389806777b81e9993599b40d8e035f,0xc9866e30068f017dc35fc3e1bc0e1e136ec686f7717da369a3de1f4fed64c981b96d84d20e4b509]) (by decide+kernel)
def s11d6_3:=s11s 64 [0xc12e987ccc3a4be0077d5e7ee17bc7ec1002bc26d7f71020cde3bab90262ff68ff21a3f5460bf508fdc02fd922e1314dc22fde0014a8fbd70005fa162fdb04daa5f44054a0e2124fc0026dde02a0a8fbd1db1f8857821214fc41bc534121ca8fc02dc42fc1068addfdc3fa87f30bda3f18f5daf59205e95ebf884f11f869a07b,0x36e21bb04c9b308547def97f6176d11f00db886e]
set_option maxHeartbeats 0 in
theorem s11l6_3:s11L6 s11d6_3:=s11g6 (s11h 416 226 [0xb045c43c417ac6e712d078d73deb2e368a7fef772d93ad3043ada0b72b4679f41a35c685a68327509ed41d868d5fc6b371a0d8246135ee7f1a85f13419ba1f0eb53fbd3f8f63536b0f55c7f31e89e2d8c271f016b71bb1342d9353d84025df78b587a3ec6b70b40ab6aec2f9520b06ecadb85899882b458d710905718ac1bb2b,0x7d2bac844c9f97467a2f46087a9d1b06a130213500c2b88b040a61491a84e8da5b0acc6094820f6344dc607b1a17440ff47efbf343d19571a08ce3419d8ac066760b881be376359819b99c2e34183a0c375b42b8c661dbda68e8d68b8759df64d22bce470b80ff1adc67eb1606fae]) (by decide+kernel)
def s11d6_4:=s11s 64 [0xfb44f903a08997ec1800136ef01505f57078adc44c7e463517a5ea3fa8136bd2f304e63f1d942f10b35d8ec868bc57e791fd880b34fe54c5daf98ff54c5dadd8fdd0667c9006edd0a5002130fbd70006fa7e16ebb5f198bd7fd1fba58c10b6126057b143003026d82d221804142c7808e31d126526306ed431fcc0026054cc7b,0x22642cc10dbd05020976d4e2125c9]
set_option maxHeartbeats 0 in
theorem s11l6_4:s11L6 s11d6_4:=s11g6 (s11h 476 264 [0x6d33c9fea192388ee1bcbb9d0cae92e20d3ee712e26e5356034084158bb1081a0bd7e9bf5fcde5f3a674b8e6cafbe974419bc197160e5c60e6120a361d0a5c5fbfd77c9c9f9cfeaf2ebdcd7b3d3bd55e853aaf137e718424e4887cbb1626fac38944faaf559c4a28bb0305cd7f588879c6d148dd50413f9762cb8d60e6abec4d,0x389ef041a3d1011a562340f6e21b585b26a7b2666d8c30320e8f42b660660ae303033703acdc60606060607ac0c0cdc16ec4c298bb371fca378cc0af2e2132b15e4e50c08041058d9d0f4fc975475671667d39c44924641e975fa5c252825b89b49af2f1c4fb8989efa6b1fed2f1613f2cd675edd1ade5ecb326c4fcb44b65ea,0x102cfb05a293fd8d13e2d018346351650ebf53ec6b47ce3d6e3461b0dd06c76ba33638a3e398b47f74c7313c13e0b58b107]) (by decide+kernel)
def s11d6_5:=s11s 64 [0x3e7d7d47efde71fd7117a7ad09f50c0079b710b90fec7efdfe0feb86754e842e687cfb4556420b8d0b13f10b61262860010b8fb74171fbf790b93f00b72c8203150e5c7ed09f007f2db9f692e1614fc6751a13e0026571f022642cc1051969726ed09f0099b7f0bf04b71bf4f41050b1e0238c6c49949b719d52e68ab822b777,0x31b77f514c1135dd7105d403447c22fde00149f571619d]
set_option maxHeartbeats 0 in
theorem s11l6_5:s11L6 s11d6_5:=s11g6 (s11h 462 327 [0x5a1ac075261e89dec6888f120f7dfbdcc7b156dde443a5d0fa346c5307d6e0b4507abe05d0512d666c41a69109e0dec6876fad4f8f42efa9f18750c3d068827c7bef2ee62d64f8d753fd8dcc108d0ad27c0d48daee77fa425adca2ca9f8ec748c939578dbafd9edf46318d5250f5458a45cacb67b7d14347d8d18571a235f8d,0xfce785735e2dc11a56ee5ebc530075350c0c0d058de998a8a53f9e2670e34cf06134eb8281a7d10b15a39149f0ee61ed64f8c471806b049848653e2ec4db98a6b034452901d5b286a0699a4933ed238264eb6886acccb66d07a1be23413ed5a7c8c8f44d218912eb569f149f40808c0c0d057c19b8d33640d0b187bc1ec6b413,0x2d8b39019686c20db83272632a14cc3371213bd880c654e83603ae25a7a5fc8f4fb9c5]) (by decide+kernel)
def s11d6_6:=s11s 64 [0x7ebd388493f0009b7780a804a9f3d00732af5fb04c808e653f00af4c464a0900052d13cc4008fcf23fb10bf4c8fec10a5afdc0fd268be2b27e5c23e1e20fbc7e40e33a9f5f91f889bffa382263829f2033f7044df450fc674844da27d7dc251fd719ba7ad1422e013516e11ac0ca5c33ac78b9a2ae02021d046043b09005c7f7,0x504aafa003c51f025517f41604aa3820e6d1e17e3]
set_option maxHeartbeats 0 in
theorem s11l6_6:s11L6 s11d6_6:=s11g6 (s11h 430 378 [0x644f621adc5d8819ca7fdfdd6f29f272664195e6e031fc0c4f192a3d899b80c770311c5992a2326e0323cde5248f620194e0637818be061f8184e15d88193e06439bc9b94723d8c2018ce9fed8325c306478190ede949cf4fab9063f818ee0637818ce57220317cda4fa49de8315c206278188e8520c3f67e7faa9060f8185e1,0x7985f042f7b67fe0cdf560c0c0cc15c6c1a0e0067f8ffc6c4d8033dc360cef1ff80cdf3657d8dd6909303440c3419ae06679b88198e04580799c7e2c89f5b3751f06c69126832dc9090c9baf6122c4c21a0cbf324e3c8861762068835e1d36792c6bc493dab5ec032fc5a68c55c4d6046bda20065b86deb5b86f878d13e6f321,0x2db8ab6eeb160d58c982be0d07264158237833fcd60ec91583056999833dc5636de55e0cef15a8e2ad313e5cffd81a3e8b2d0687bde5c19beecad36b190ab64363fd998345c15abe3e1166b0068798612690d068]) (by decide+kernel)
def s11d6_7:=s11s 64 [0x5b9ce87e082858f011c63624ca4c2cc10c9408b951b806026078b26d455c4f43c53700c0469901926a83685d2af00a73c8202155e5d23f245413347882a20ca092a0ebabc129df68a411337be245471f099a7da10541d75f9643c8211e2bc12ddfe8a5fbfdb881066f7daf8d27a00ef613d50bdc3424a85904584045f8a0957d,0x4db25e8dd8fe432]
set_option maxHeartbeats 0 in
theorem s11l6_7:s11L6 s11d6_7:=s11g6 (s11h 596 419 [0xc49a56453367484871ab3dbb19b1cdf85710a13584471860ce88d6e317eabda81cdf99e0dbda0c238d88c60c61b64fb1d4e835fb1d2d143f5af40a1dc2c40536822785826b762614c15c4d1ae30d060b053189e55c40a7b038e9031a7fef29d56256a03acd1d26d1dc8eb3c1fe358a85b7ed1c33dad052664db526b1a255cac6,0xbdd2c609b3f5a3bbd4d23bc76cf4c6833639bfec44e5085ac3b91ccf08e88d6e319eac628898fdb79bf633c2536f492d041029225646383181f7b0ec8570c756115a0a0462ddc14da29e582ada8b0ae26b3b8167ba6a7830740fa1bf1fbaf06108b133707a177b23a4a530b409b30ef1db9e0c98d1a79d232565bd998a79dcfe,0x120e8e41fed61a9d1dc8e15c60dd56655ac0c24904d116f1c35144b08f4dd56654975064d44a6b667b70de566953ecef1d3cf68a89653296455c8c29b45548083d6c420c98b6449556b34ada3070655b42b8bb134524f6131aba57c8da19b8c20618181058500f63081860619b8c075337ebdde85a07a9a75b]) (by decide+kernel)
def s11d6_8:=s11s 64 [0x9f801068faf70417da3c2fc6fcd2f48240e2124fdf9c0025dde023540fbd6835d03ec123f4ca0830468f855a3d05713f3c823026eb7e818e973c8210be503ee02dc31c3e79042fd3202809b87090042b940fb5d80e085721a0fb5f9e44c8fec17047e11aa0019977411831b77f514bb8020dace64b726d1ffc5b918b25e93abf,0xd0a3ef5a37f1fc01e6bfe1a42fd058]
set_option maxHeartbeats 0 in
theorem s11l6_8:s11L6 s11d6_8:=s11g6 (s11h 534 449 [0xd8b1342f906c1f0e1bb1b07a381efe061081b07bb9b884ffe0d80f6737f403d7c0d83d5c0f4f76360f4703cfc0c03b5c17913701e6eec312cc03bbc0edf729cf601e7e079b981e5ebff07678cc89e7b60ec71a9ec2c1e5e1860075f98dc84d902d857fe36dd872526c15c3b2b3da00f07083b67b0d7046b37119b7b66814126d,0x40bdd8c1027078407d3fd86c604302103fdcdcfff6d160fe74ff42f906c1fbe080b96626c0100f0d8401d987b407ffa7f8c0840ff707ffb603f9d3fd9170cc1fbe07eb86103f3c0fc705c60403efcdfdb07bf807d381f6e07d78109ffc1b4583d9cdfd00fa70360f5703e7cee1f5a690be41f2e6fed83dfc0f5f03e3c0c99306,0xaf07b398219e03c218e410bf273fcbb7f0b0085b8215e08538213e083f820ce084b820be082790423c041dc10870415cbe4b83d7c107f041dc341fbe07ab81e8e1820de083381f0e07eb81e9e082f820ae1984d36104f036a3b60f870411c998081f901047040fcdc6aff8f8422b7184266ec4c86394204e4098e5109b0840d8,0x16cc9ed1641f8e07d783c210e109bb119843fc27d6ee1e56dc4c10f73581efe410ef010ef08201e4c200ecc1eee0f64bb1b08078180873903ffc6f4a550d608739b086f932e26ed0d086bbb181a983fdd9bffa64cd7fffd19b6241af83603f9c]) (by decide+kernel)
def s11d6_9:=s11s 64 [0xd608f3c021e41089884fc123e01010e1a6e0105a43050bfc34702bf3c8fec42fd323fb041829016170c40486a5fa0eaf421fc20c52f53e47e46241061369e8a79448071f841924a7a49a992014020c81300a34bfe8bbe89ee849a9fa86000835dc10a7a40187e1060ae1f1e846043b092800c5bdb1a14b68037f4bc21fcd0a7d,0x7061fbf38004d8fb7688a50e04123f4cc0571b1f3]
set_option maxHeartbeats 0 in
theorem s11l6_9:s11L6 s11d6_9:=s11g6 (s11h 352 497 [0xc95c66e2685b0d1321ac35c62df1ac09ad651d0d64d51c66d4b7508a39a6699ac9bda6881a86b2693c227e085b8221ecf0227e6b208778226e08978608738222e0893808838223e6088b8215e666dbc214e1a27858c0443c110734213eec4f10c168410977693c21ee2f39f9a414565d7b8437c8211eec4fe9203f3cd07db846,0xae08df808e7b36c208e08e38237e13c207eec8e20236e608d78230e08d3911fb184119f26c1045fc119737630303370231e6ec64c983684d0461c117f7636dc08bb822ce64d34337717f3c6c22ce608ab822de1808af864c983684d011673636305719b8c0457c263698115703637d85a08e114f0cdd89bb1af5c6f630c342b8,0x6c238e43016208fb823de08f38230e138473dee11df3b845fd9d3b423ae08b38b8455c86023]) (by decide+kernel)
def s11d6_10:=s11s 64 [0xdab890361e17e37f717a83e0710927ea1800136eea828104bdc3ef5c04464f711032837a40a05d01e771205440988110fc1115b6e8037107904078a2678407a0deafca2dd32fdfb825f8a2f41078b6e48f71045681e22e685080082a6035067c3437a85101054a06f6e208ad03c42a51f8460c5bc00a6b422fc52118a04db67d,0x3527e002359f089f8014defc2b8b1020bf51f8028db]
set_option maxHeartbeats 0 in
theorem s11l6_10:s11L6 s11d6_10:=s11g6 (s11h 380 575 [0xacba1713c42ad1251a671f11252b0f4e19881861a0ea3d6a7d6d8fd6278ee261c61a3adadc6aff8f8f4ba0ccd7fd6d338f8977b14cb475f0f132ea168d8fa746a38911f6b00789a10ff1ec14dac2b68d08fa8fb7b1abfc23ed123e56d4cfa8bee7a69d4b3ad5d8bd6dea13d8535bdce4a73c6af7ba6bfb1a4e4536c3bacc5244,0x27b4137957f743a30bcc97fef60a0ae3b962e9f46d861a099810571f136da98d5e6d5af897647daccfa507b467935a6c596877b04b1ab1301fed03abd1ab25a1196eb6b00f13330ae76d68fb5478fbf6a8c2b6b59224257f99b21aabec8e3bd370b1a22cad5ff1f23a464bad4c339916d0a1ee6c34dda23f5a6c7dba56d]) (by decide+kernel)
def s11d6_11:=s11s 64 [0x50117ef000a6f561fdb0b384dafa220a50710927e0012eef010b3d03ef609cde0940426aa7e15ac0e9f8231fbdb0d34f843fbc0023a28fbd700047a161fde0811d09b3ef5c108428388493f000977780847681f7ad268a1c2902405440310420c0a09171c7e016e217e089bd370036a903e1a6031b5481d0d1c2afc42021b57b,0x1c4249f8004dbb60990976f4ca50e7c81504703cd82]
set_option maxHeartbeats 0 in
theorem s11l6_11:s11L6 s11d6_11:=s11g6 (s11h 428 599 [0xecd7d05247b1df8ea292af3d23091c56711264a4b9c90f011ee71232174ac97372087d25250b10b292424d483282a181b1476c9ca42034e83dec0f1813ee62278a0615c61ba470613317a9edd8804fb1d16161e91c6082be2ef1c46d340f736ebf47b181818181335f064c9836d1c4d02d891c6c8f15025d1b13308e3041b133,0x8232ff05f14a5a885d9841ec5aa224fcba745a05b196d82d15fe2417ec4d05d9b5b615c4d661a09057103410585711bec3d0426dc6d7f5f0664efb7126699fb14768773882c42b8d6a57238f63198c25d828108199acf2f2213b23d8fd434ec8c66207d78315903d3f42f23a37239ebc0fd7b7131be7a582b2d5a135af80b1e9,0xa62cf457]) (by decide+kernel)
def s11d6_12:=s11s 64 [0x60004dbea4245f8ad9663f777f9c59b722f20414284802dd7ef011c5361149af7821eeb10927e15ec50c00bb882cbd8209b4305fa847ee010b20842afa08d125a050a1c424948bf50c0141b72af424b048388493f0009b76d405d5bd2e7432d4fc264fc58f02644f59f161429b0480a14388492917ea180182367b84c82a07fd,0x38ca4d7a8]
set_option maxHeartbeats 0 in
theorem s11l6_12:s11L6 s11d6_12:=s11g6 (s11h 453 75 [0xf053dc9b5850bc14ef0d1f029ce039f829be064c68535ca64691c298e0a5f83c0a4f81a058f051dc5a0a3f80a3b9a58533c8292e649b68296e180291e0054e02c3877b0533c800a5e02eb86a290a638290e1dcbce14bf212614b735dec14af0d0b2b0a53b38527cd80a9c14970523c0521c340afe0a2394c851fc83ad6c28ee1,0xf80aab82a9e19a98772399e03fc421ac8b0aa38426854fc15373428be0a978143e017f82a4e4d5e9a8645b58142ef7ec99704d415170c158d0a97820ce02bf805de68547c150f05c2a4e02a3e4c05c668e864c2a2e378543d9e114701c9c0cef052bc30541c47c029de6038f8ffd053fc073f3429ce0a6bbde0cdf0537c56143,0xb87c6ec40a272be3f04d9fb056bc06f0acfb7f8c2dfec15a7056bc0569c6fb1bc04fecd026d600acf840cef1c4f7f9bf3c228e4cdeb3166158f090c32ac8fb59927e153735030571082b4fc2b0e0abf8b0a0f8273e0abb82ade0957820fe083b980e9e013b982abe0aa3927f7815fc8bad8134e064cb8153f3402ace6a1180aa,0x67ec15d70af37f8573c2bd05c0af395e2bd366caf0aef8417415d720ae791ef9f3c2b8e02a7e02979a5c052e0adf984f3db9da66d79fb176ce47187f8dec49a7c]) (by decide+kernel)
def s11d6_13:=s11s 64 [0x121294fdb1c65260d7bfb94866e9f850b0e309329286004165441d2197b6e11ac7d70cdbbf38a4b6efce15ac2b35022b163690c0a16ddf9ce36efcf49b77f308c24bb8018d9bc00f5742983c2c1136ddfd482ee002358d830267e42fde0238c6d49af12950060dbbc00fb089f8018ddbc00fd147f78001103e7afbcb1c7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l6_13:s11L6 s11d6_13:=s11g6 (s11h 657 701 [0x923a130f043396dd89b476fa424bcdbb2de4643ecf446755cc59b5581b3f3eb0099ecdc8eeffb78ff46dfe9976de2b38e884bfa84c2c20971995613cf2f358d3cfbef76de3117cc53b7e7cf73a30713f712f6e88842181f5227fb96d6361069e366e323aad4f49b8f8c1a95a1340836c5f6268627bbe6e2af0b9fb7532e2997,0xa7fa97118ffa25e44f7e8cdc913c4bcf853ed5465571463688cbc4634f0e0a8e8c6c3ef8c636b34935270a8823770bfdc96aa6e29beb46734bc6b42a89c6da230eb49c962a6d2bf98e95e15a0d593a8fe5fdc79daa5297ea5c554e711b300971392d196cc21a106db30a5653a31b08b262757396705682a329710f1265d23b99,0x6c194b8a095eb219cc62743e3e06a8273883cb785d8cb29331127516e4848176533257acbe73b72c318f46f85ce9494d74c8921549a586d6bb58e9eb4af453a6a55e030f8e39f21dbc563a426deaa624c2eb5ba832b231e788d14a395d2da5e49bca832e74f1fc4ba39ccce244945e548d0c8f3dbd5e0da248987a4fcb5ac9ae,0x92ee6a38f73c4ccba8754e79f3cc760f16896d52b74a07e17acb7f489ffbcba7f1886ebfb2942b8dced272ca1de5c4682bac424b48ca59cc99a135242256805b21714e74827b7d0f2325e50ca29ce3652d2644cf9a725910b3fac4eb63a91c0f18c29738b29483cace76922712e3a297797143b897b828c1949ce76525c7770f,0x3d8a305b3573f181b3fd72c31bff6c874437fb1134b4329032d6c980decdd8c26d4c7256a]) (by decide+kernel)
def s11d6_14:=s11s 64 [0x8a8b92905e09270941fce6de5050af60a0b5015a90569a90ce4e23470e85668562bf7dedfe142716f0470e9f92227469eff240ad3f9277583f24f6e1208bf7093eb5b17eff429c7f2444ec6dc8133e56685628142bf6c71af58bb9208ddbc24fdd8bf784829d7d04bf7deefe48c0a90509f5ee022385fc8a4dbaca8240949c7f,0x63d766ee89]
set_option maxHeartbeats 0 in
theorem s11l6_14:s11L6 s11d6_14:=s11g6 (s11h 473 723 [0x9d5ec912482b6b0d5b8355e0d5398348e0d4f8352e693225223ed2b42680c6781b62d3068fc1a8f06a1c562adfe1d57869fc1a77069bc1a670697c1a572190cff8343e0d27a3a1a47068fcef60d1b833fe2e1a2f08344e64127dcff7f9b90d078198956cff55a898af0ae373f4c2d6e4afcfc325e57eff041a1f0abc13455882,0xc1b0737ea1aff3b8be1af70c3ab7eb2eab5360d4bcb6a261a7f1be1adf06adc474261e0637c19cb60f4c34ee0d73835ae0d578b18358e420d7799a3bbd8357e77acfc354e37fbf46215c152fe367e7e4bbbfcdf0d738fc81a5706b3c1a9f06a3c306b7c1ad71740d278359e0d4b8350e18358e41abf06a9c9868bc1a070635ca,0xb471ffec666055bc595d4cec06cfc86aad4bfbfe37ab2c28c12b15fcdf1bb1ac9b08a5e5a50dbb9b3d855cedc64c6e70db79fb7fc366e0d8782fc342eec33280ac50dab8bc2f153ada06d3c5e1b4706cfc06cdc06bdc1b2f306c9cdf285f7644cbc566c713356d18363e3fe1af70c32b7cb2e2a609539694b8860d8787f86bdc,0x10c1bb70199f665bbd80d778419973be01e9bbe198f06e5caa351678fd8c982e3301b8f06e4375e60341e0dd7bb3b4cdac6cec95e260374e5786e7c98d1dc0f182b126060cb787786e5c1967337153ea764371e60d378370e0dbf832ae0346e352c0689c85fed91e5a20da78363eec64c02a95963a79d16cb386dbc1]) (by decide+kernel)
def s11d6_15:=s11s 64 [0xd105e423f08d60655c0046dde007ab614db9028da84f880166369c51b708593f28b1371027297da8334690353e117efbcb2fc45a57b9698353f00b72c8209257f0621f94bb74195f00c1b778002376f000a6362099bd9c7f003c6860803c2bda4fd2f08468608006fd13ec38093751a60b3f822015db80936d1a38b5fa088277,0xc5a20b94850b76862]
set_option maxHeartbeats 0 in
theorem s11l6_15:s11L6 s11d6_15:=s11g6 (s11h 479 887 [0xc562a04cef5acf2ed9c47a5dcd8b254c17a64c8f153da178da87a22eb16ea0c99306ddcb16da098bf5ce804ce5bd8466216c6fbf553cfb338849c4ea5efe54cb5f126ac4330d4c7363d7b60531358bec4d1ef6c4cbd8da8e810811abab3bcb8b31dde5e76426469cc4b06d457385c69d454ce3a64f38232cce1bf1c4ce218ccb,0x97734e97ebd8cc2f5345890d92553c16040b14d43186a2c55c6a2c19babd19369e0c065a91c61102759315789a1e3085f3d3a05d8378d66060ce93322c4c20e81e3d4cbce29acfce2d9f162c7b7abdb30f4d5f1db9da4e2d52f81af62648435322d82c6117bc46c097361ec6e6c09b0254c56099bdfa3307a619cb0ee71e960c,0x6e30e82826abe0c0d10c070b78af6e2648409bd8d2de66c341074119c61671e8263170a5]) (by decide+kernel)
def s11d6_16:=s11s 64 [0xd5028496155a3088307a1c69fd6085a6eb72bfe4211f2471a9fbfdd87f1014e9e920af4dc41f5a1d28fd6284ddfdea441d5f8617c4056ade01626efec22fdfe8a3f8820bd3a302cb1022720004da19982c4241368106669f84d919a7a346211f588497e2d21729e84dafce849fb881b141790e001774fde007828fbd704427b,0x1fdfc400231461305cd5f900aed0448441ca41b84ff1f880d34ec2b504a52]
set_option maxHeartbeats 0 in
theorem s11l6_16:s11L6 s11d6_16:=s11g6 (s11h 425 912 [0x180ed511ac12b0da9300b402e04ad893c017360619803a26ec1cf6d7c3b5371b3f1ced0a3e3feb6c29530e9bc1375f0ed630b55242a65d21ad4954c3d665b94fa233705813a6fbfd4ad817c58ad39154bb7f60161b0c51bb130c21c642561b18cc3da0c82a330af041d8bb06741d6e3076649e89353355a17b0b126a30361818,0x89855d1ec37d9b898ba1eebfd96153137ffa34623f63093ad32d26f16889956bd2eb02c295b055ec659807505e275a87f5368d06ad3bb41ae08a3614a3030267b076845c115b82da115860a1570450f62b1eb30257d6d1d28e0aa284d5ed4ccf045ec648183a665d1bfe9845a1170456059f6239502ec60aa37ff3cb898770b1,0xcc5b6cc3830947ead4c0cb8a50f4c6b7c52a6674ec76e3233b0f5261057059086b]) (by decide+kernel)
def s11d6_17:=s11s 64 [0x30830517b01b57f91115f5fe40052b7a11092fde0014c113209e8a5f888a3fb0a51fc00408469f2ed05ea023062ee10229750016eb76986517942dd3f7800519d9f7ae004e74fde00425147deaea883b1fa098ee002359f6c28b2fa005e5011094e468c8d17d6727fa976193e117629081e4f40272a3ea1007c5bb0b87c6157f,0x5ebc0011ac7800333af00046043a1246c]
set_option maxHeartbeats 0 in
theorem s11l6_17:s11L6 s11d6_17:=s11g6 (s11h 579 416 [0x9208e670edf83b6e41da70efa1a1c570579c0d8f076ec0dff931a1daf01da720ecf877d00767c098571c22f9d82b7e41cdf30765dd899210268d5f26799d86831968c5bd3ac03b1e4c2087b9948d0ec399343afe2f5af613c3aee4da0c0c0dd882e1d7f328e82b579f8a9b4ce07f620ebb86843bc9b392e7eaa601410d64d5f1,0x8797c93ab616c70795dda43c7e0f079930793cc1e4701e3f76078dc1e2f0789c30781cc078dc1df70787c1e07078bc1def077fdd8c1e270787cc1de70785c0783c241e07077fc01df7077bc1de7081081a57d95b711655c2f48b45ec833b1761670eef8481984f0edf8b6ad781ddf0cc1db76760b8775c1dcf0337182e20ee39,0xe6c3dce03dbe0f3783cce0f639dc5f331464d016ef07b5c1ecf3616df0795c1ec75ffe794941e5f198a1ebf269742f87adc31d64cd56a73fcba4ea016d7091c81e97343cde0f2b86466287abcdb0c2192487a3c1e67761683d4e1b0f4f993032c9ec6107a5c1e8f05c60407a1c93ab61e7f01e77079bc1e677697717da3268ee,0xc333713198bf243eee0fb7930b8383e6e6c6c5f5c94407d9cdb0860fa383ebe0fab983e4e0f7f83d9e4c2bee4dda0426d7250fa7930b7f83e8e49baf03e7e02c0e1f370d02c9e426ec6101f2f07c9cd85bbc8e52485703d2e0f479907c7c1eff3607c5c1f0f07b1cc07c1c1eff3605b9cd0f638b6f929b4c1ef70c080f7783d9,0x160c1f470d8160727b0320fbb85c940b97b5ec245893703ede0fa782e4e0f9f9930701c15ff5ff87cbc1f0707b5]) (by decide+kernel)
def s11d6_18:=s11s 64 [0x5a825289b28116840e81aa81b28122853a865ebd78002358f75df5f74337a292c7ed0ad6f5fd44a57d00372dabde8060dabc0011810e8491d0c626cb022dbd7cd6bfa903b03c581aac0d960489800a29d3ef42447ef00046b1e000ccf844245fbe14b7800914045f8a1e14f455d3e44abf1c100808d21130c8f802034089847f,0x32be01836e486276108014fa7e29281]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l6_18:s11L6 s11d6_18:=s11g6 (s11h 712 998 [0xcc164cea323e95c7580d66d5cf2e1fb70571ac5b4672149b96bc5c4d5b4f6e52e8b134dea07f1c1fbf2068d40fdb9a4e583f4ecedd28b4fa50fcf8d788687e5c5243f5e23820fd386cfb50fcf9985f02eddab1f8a1f97337107dfc34fd59415907e3c661fcbaf613083f0e339fea2c83f1e0fc3933fd5a4a40b99c3efe40145b,0x30821c56207f081dc206f0819cd35acd8a0817cc0815c1eb4204f6bc408e101f8ac2f101b8405e6f58a24c404e6c403e100b9a200f1ecb8a2e24b8da898400e0fff9007fdc987fbcd2725e1fe7343fbe3dd5b0febb5f61ade8ac1fcf4710991f1fed3e15925105f882a30850fe3b36069997b107ca870aed71152cc2543f7ece,0xa4ca782b8ea208f081fd01a880bc1fef0ee1db9ee21076994fb7298758ad107f841ee107791dea1d6a668839c5eb5e9d481f5f3596bd020df30835c20cf174f150fb38418e721440ee6100783fbe4cf2549d4bd93093c3a55235697882fc79a97533a95b03ebdb8c20b76bcb4c8105798105380413e2c412e10478687a28206f,0xb0414e18407e6101b8402e0fff83fce0ae21a21671c8bd9af2f5e9083dc20bf072a96332d7a2d760849c8399439627b30c2147080423e106b839d75e0857c8bd7a648430845c20cf0825c6bd0855c214f37102010a3bb0421e4213f084dc6bc6109797624ab15c6ec10778124f060424e108f8422e1087841de4b29db9cf2772,0x21b71af2cbc13587713d56d49b5886bc1d6bc1956d0bc41d313d0869c219f17b49726f28d45bb98d2fb89f5b4b124c19b569324df56e210cb8d797979afbf6278863d5b4381407a2634430e4d251664470aa42a082bc9b24a20570811c8403e10038bf5e20ff05e1c4a8410e1ea7af42042fe10bb8656a7349c6a9129af10b78,0x33349443ce6420bf0e626ecce21ef038ca9ccaa5c43aece21e7268c29743b9998877cc30330875c6a2b5b6e1aabd89f60873cd4dc4def26468871c1acbaf2c10dfbb11e52ae2ecd786da87184]) (by decide+kernel)
def s11d6_19:=s11s 64 [0xb83f0bb5066fee5fb0dadc805063d7e9d29b8568dcb0ebbab77e61a69bb008d55c04a4dc52502b504a520f504ed0285038c8206ca3424e8156865ebf78002358f7ddfc333e292c0ad6bc4a54006e5b76ff60a08142bb801274fc327c2043a7638a9f1e947fa366bfe401011a8f7c317e15ab7921296ddfeec3f800a74f430c5f,0x1ba9fa038f4dd57e9be40101d7ae0040bb20cbf]
set_option maxHeartbeats 0 in
theorem s11l6_19:s11L6 s11d6_19:=s11g6 (s11h 564 1083 [0x3cdc62cf568dc2cad592a6e233d4ce90aa19642111b8440eec4566a6c2a2247279f38888bc21ff0c0d59ae1abb0a89b3111388e088fc9934b9c443e4320b428221708a46ce088dc5e222f0889c221f0885c6aa8c242ad9644f1b0ba8883cc2207087fcdcb30ba95b2f6367c2c18da51b12254f6043ee648d5705625f64c43671,0xa34a7a67ce687a22a708a7c8ba55bd6575abd497db8cdaf2889dc5c452e6e21236a7e684e7664714ccacf9c451e4754d4a41b9ce19c451e11438e4bbd33710497603b25d844fe113b9a67aa42aa381710dcd26c2a2247089bc674c0897c224f310b2b4444ce619b882e8259058322e9ec225f3733a2e9e344370b2b0895d9889,0x8451e4f388c5c22f7159408c7c0bb1dec802de118b8408c3cc230708bfc5a52117b88e877822ef20450e4f3979420ae3376303371df2e22e7086b8833a6ce229725c558b88b7c22d70df0d445ae6edcb9f1e42756b10c2ec40dfab7388b3c67a8d1163908b1d9e22bf72968f4456e1157b316e59596ae5106fa4f5d5113f8ce9,0x86ce3bd9025eea238308adc36206a9edaf6e308abc3441153d922c4bb1174ceb3ad7964218ce82c484672388dbc2367210b38588d7c235721153b3a0abfd697d26611a7814bf9d28e2347308a7c282a88cfdfd5d8a3a6232f08a5d9d065119b88caec43bd911c1df1dec842a7528e671197908b9d9a14abd6e08c9c89cb08c7c,0x1d85a458]) (by decide+kernel)
def s11d6_20:=s11s 35 [0x708053851a61d5f856900a7da331438b18f468fcd17b463d211442188411f856a6ce4d13fd09ad13c57615a1a69f68e4d13fc34d1a26b44f10d3483f0a021a3213fca509b92d48d1fea264ea7f]
set_option maxHeartbeats 0 in
theorem s11l6_20:s11L6 s11d6_20:=s11g6 (s11h 218 405 [0x6d77b2e2a15c2d0232f080df037ae2c37ae0ddba3e61bd74711c786b82f8c356d1a59ab660d1ae3090cc0231722c408bfc84098424ae08e1cc90503dd88103056206ac45ee0458bb10308045de18121908dfc20a03842060684ffdd95a186f61682b859570388558864cb45637c64cd1c3a2e13cf11bb80e8f9b8c993068958d,0xce84ef2dde1bdf4700e3084995]) (by decide+kernel)
def s11_d_6:=((((s11d6_0++s11d6_1)++(s11d6_2++(s11d6_3++s11d6_4)))++((s11d6_5++s11d6_6)++(s11d6_7++(s11d6_8++s11d6_9))))++(((s11d6_10++s11d6_11)++(s11d6_12++(s11d6_13++s11d6_14)))++((s11d6_15++(s11d6_16++s11d6_17))++(s11d6_18++(s11d6_19++s11d6_20)))))
theorem s11_l_6:s11L6 s11_d_6:=(LA (LA (LA (LA s11l6_0 s11l6_1) (LA s11l6_2 (LA s11l6_3 s11l6_4))) (LA (LA s11l6_5 s11l6_6) (LA s11l6_7 (LA s11l6_8 s11l6_9)))) (LA (LA (LA s11l6_10 s11l6_11) (LA s11l6_12 (LA s11l6_13 s11l6_14))) (LA (LA s11l6_15 (LA s11l6_16 s11l6_17)) (LA s11l6_18 (LA s11l6_19 s11l6_20)))))
def s11_x_6:=toC256 s11_d_6
abbrev s11L7:=LevelN true s11_T 7
theorem s11g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s11_T 6 53 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s11_PM s11_QM s11_C16 s11_x_6 Wp hs=true):s11L7 Wp:=levelStep_fast (nx:=s11_x_6) hs s11_cfg s11_l_6 rfl h
def s11d7_0:=s11s 64 [0x2057e21012eee2041a3245d317e1d23e3be0774098800410809524238121029a034438292815a825283728c1142004081408e20621471030fa38810551c401868d0b4a04682d490153a388046d1a09941e742cbf3c8fec42145fa647f609059d2e2041a3245c810023212783013f15d0fb8b1bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_0:s11L7 s11d7_0:=s11g7 (s11h 1390 56 [0xd0619b718631a06333105882cc9e3c41042b82158979452660fdc798c6c83f77edec1a14e9b183021828f14d0cc2b88cceb884ab8c1d9ab10a3feccc5a083a2df104ab95f6341613485b830ae205868420ffb3316998b7050a642be20b70407b1a1620185d0c2ea6c273e85db8bb109989b83d46619b4789d76309991e022133,0xab67b1df857060d59b02c27b8882c414280e81a9457465bd8ab4c1101c410c4be963323db11b43cfec932661c1dc4623f687dcc8f118683b4769b8d8d71a0c332ae08d3c8c622fa31e237e88c6c0c6ea6dfacc1492ef98740a3f4db1e290890b3634c1baaa590c1b1e3d998284c681ccac0e2301fb44ee6478e60c4dc4daadb8,0x840dc8eecadf4813e72dc18d71a0c99b2df41d02989d12224d7325a089c61e46926cee96ccfb23c18bd3f2c1d205dc463496b726647b60a1305fadc6722050c0ffbcb63480d31a975257f1a3f8e42b9be7d4f621dd8b48142bddb0fc9ca68f44c2aecceb3ae092905934e4eb958d119b6332cc590cb046dee2818dfb5dad5f37,0x906a479a139e4bff99f5242aa18363c424d49c502fd8bb06cdd998cafb33238213717630d5a0cd047eccd030819864c599b6915fbf6a6e0c8e957183b2ae3f0fb5e4890d0cda5559ec5f2421d5114a0992aad8d198964a1e3f9e81a914ddc5d91e217666d830e57a83ee2f41353306614e99045f59a2b108c2336d080fb9d41d,0x57c3f14bba66c1d21ecb71faf75766b0fdab2c91aa19c78571198582d82d3342330e23623508118b23c4cc2b88ccab89a3c7b105706c1c04ccac0e4a291ccc597720163f86f0ec9d05b05a663066135ee4292acde921d4935ec1d60b4cc6b31065a0e1ee0ef1c696c89acb346d9bd27299b9f73d29d24aa96f2e25eca1cc7ac8,0x261691ae106a220aaf8b70404042b88b0434f442be1f84e468844166681ec5d884cc6108e8c342b12247e0c4c4cc601836431882b9b6403fac666162067a574617433ba9a13ff504a053ac03ec4d2448fc6ec744f3a739cc06c0f60c45d4e807eefc4f1d0965cd85d99b7621014210d7d5c81c2b8c5decb7e3f140d16e0d0210,0xdcf70135f91e222c10c235f885608e7a3180f3a524114cb98318c6311572b3edf508828188b995718103886aa094aac2b9a64d7ceb8c01c42d508b7e3f09cb56d041f63440b0c10b193]) (by decide+kernel)
def s11d7_1:=s11s 64 [0xf208478bf04b77fb71020d7e6992f613cfdef0853f7bdf0b00010f20844c80825521341cc83250b80a5884b1fae19d477ddfae689f717103a15b86844d7219e8305fa847ee010b21e4104b9e206281fca04cafca2dd32fdfb824b88106b9079041fea5c5ec24823504167e3361fb0b30608a1004c7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_1:s11L7 s11d7_1:=s11g7 (s11h 1352 243 [0xfe057b9270770e00aef360ae702b7cc9c8f18013ce1066a80251c8408f701bc3b05c056b9b80acf1bc0e00a370277c2bc458320f4c770477813bec170158e5799802afd582adc0aaf0907bb027fc0aa7028bc09d727d8153e054b81b1e0a8f3b826fc097f1ee096712fe70543814fe0120e40257dee024fc9a4e0239c08df097,0xf166ad0172e05c7bdc0170e05bf816ee107eefc16de05b38466efc682d7c0b5709c32540fd8dd884f42cf80b4f26818ea37667c6b882b8d13263305779b0e300b3f0233059b986b80b2f020e8164e0057f813330573815be182b89e95c5d8c1c42733058f81839982bfc93a23c649388cc618382c5c0b0f32723c61805839815,0x327c0c97340191e0fd5f06439b80c7f7622c10818ee0fc0467806079a16818de5ee0c670317dd896600c57162bd89a0b5f560c4f00c47030fcd339fe0c173030bcdc06139b886060f842be1f80c17760303cdec60603817fe05fb817de05f3817be05eb8179e005e3805dfbb42662c05db8175e109198570174e040b9f24e096,0x6bb86a064fa94e60c4702edd9ec0806b79a00d670357c0d3700355c2be0353c1e201a8e069fbdc4d16801a6e10af834bcdc069381a3e68ef1d00d17660d0f078341c0cff033dc813f966067790987fe0cdf02fbc0cd702e3cee0ccf0331c08064bb94e60c3f02ebc0dec6012eeb7eaff6332421032fdd88196e06579a0329c0,0x70ae20df06416de0cf80387c86838dc00e2f00e27760351c0ccf10a41c3e070b8070790381c05f6037fc037dc0def201b4e8f06f3bb01b4eec4c0ddf0375c0dcf02fbc0dc7036fc0d3f0331c0329c0c7f439062b806db81b5e06d381b3e042704bf8ae50b25f06cb8467d084c0e0363c0b8f342f124184e05b381b0e06bf84e2,0xc0b8708130e2b542b89815f075b90391c660def21a0d0720643818be05e7903416fe04f07579801d4e33074f8074b80e7b8c2797d99f0169e4d071784268178ecf9983a3ccb3074399039fc0e77083a65bb839bc0fe4cd3260313c00bbf02ddc0399c0e5f0395cdc685881c9e0723818181b4e1a0d8757d888f119838fc19aa0,0x81dae6e207a786075383ccc1e8e01e7e079b813c1b3e0f2f31983c1c5ff83c7dd9983b3c19f070f902069b815f0fc182e1003c5c87760e900f0f207839bdd94f90feb34550c0eff03bdc0eef003b9cd83b7c0ed711e00ecf37103a5c0e4f037fc035dc0d1702be0c6702f5c0ecf00e27037dc0d9700d4f0343c03b1c0ebf030b,0x81fae49c2b91a403f004c78ac56858807e79ffdb07b381f8e07df903a9c0fb719f4c1e9e079790387c17078b86131a03bfc3084207d7bb01f4e0d150403e7cffeee3630740f9703e3c03c1c9834dc660ef703bbdd88607c39b80f7f00f3f5ffa007738cc27cb603ddcffec03d9c0d83d7c0f5703cdc0f1f007eefc182e33076f,0xe087b860f109ccc21de0087390437c2147086b8219e08638217e085b93842bc10a70427c10170267c552b2cc212e40423c108721924ec3bc7083f820ee3ffd66106f0419c0417c105730413c8208e4e81cce081f81cae5fe67d8201e08178204e0080f8080b8201e04cb8ab5101007271dd801ffe07fb8fff07f3bdd9a3a07ef,0xd381adc08cf8232e08c78230e08bf822ee8e045bc116700453dd811270570135e2a15a8216e0823822be33060b93a608ab90c268229e60383208a3935040bc0e67044fc9e97620089b920081390dec072b86b8993db99f0080f90d0897909a089384f088f8202e080792b88126190110727088b8221e004d38a95ec08838021f,0x49821fe082f86a8edd8823ae4208e79a20d3508e381844718230e18022ce08df868efd9ee8136e29d43d046dc1ffe2087b820ae3307eb81a6e604046bd6fec60209e6e2008]) (by decide+kernel)
def s11d7_2:=s11s 64 [0x1420043c8210a2264049a2e242e885b022bb88d078a0b9dc4682a6e27ec11f78043c821132025fdc6cbd77c4fc04181c30182216442b824d0855411345080020d053c214d05a50f208428899012683f841dc4f5823ef0087904226404bf08334bd851170ff007de01f87087ef80fc01dd9167f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_2:s11L7 s11d7_2:=s11g7 (s11h 1199 571 [0xfdc7d8db747025ba3312227212666e4e48903052b89034413dbb1112a66c0a83078da3c4e08204ea8986863298f184427026141b19c74647ad94dc1119b7044cdd6ed50c8f6e08c859b8ca8050c183c046d15c256016c647828423f63032120890c4e3c494f617964155ee560e4a793e6538d0fe8309467064183b0284fb073c,0xa053ba19648845be20993168160ee1c11ba8a0c4fdc53821ca22ea0d03132e6dc1ea491ea296e26d7d8c860110d0613c3a5d8d14ccc42702c4319491189c2c103fd6d3b1d08c8c28c83613970a2492e965448884c1694cd49f9335723084036c40bf5dc46c60e861194cac9a9337695e8506ce8d139b94326910c2dc11198b60,0xc2a47e28050c9f550c23016c647f6473314dc69b942df145f65f49cb3067ccc5b89b8c9e19f025550d1e936280740c0869f58435c4c09cb733e0868809352821067d0587ec429bd8464580fa465a9b831f85703a99d547eb7a81d4c1d0adf9115b83d6066e072675422df8ffb0530742cc23f5ae0b0c8428998dec4201063e80,0x41ac0cd7fb3fbd858c0a639f8ef44e160c214d87baf44167497d860cfa6c27232172720877010ce87130c5e5b4660fa2b0d704ce87ec411f826665e4c48337583d306de8c35019933016d09fb8fb1b4edf44a247fd113d74cca495960684fa13d8203130d0c8f0ae24070ae367fb2df8fd034e4b733e284d19a747b1dc460e33,0x7d605a18cd489d9164e9d5b977bdd2127bf3739d19b922108d710c2d1bb2b15ec8e66286b91ccc5b8286186889e15cce97910356e249ce156e1c2a3b878fdc41ee8e60c615c40945035167c0a7559144f0ad0dce8214aa0522d6bb0bbbd0498530fb1ed56f60cd7c3d2166dbab00c1b1aff6366a0d6b8f9a847e0c4a87da21dc,0x3b3fa84f042bd74830d113c20142cc51ec606fad4eef4cd510c954d811faa1757215c426727b03ab255080483568818ebb8d183aff22266a4cde05046884f4764cd648804905100d6879227a40c724402472808c02dd7c661b0d3bb71b4e594306f7162e946a]) (by decide+kernel)
def s11d7_3:=s11s 64 [0x2c7e1d61f790109c7e016e590414486102722d0249060801320f18f00101bf014940ad048e022b34701158a38082851c04711a24091aa482528c17ea11fb8042c82012354105d502648104ba15d80f30b263f0ad4f8041080859d0e9c42f84d50c0e3f1b94f805f99da7c420211d44050c0a09bc0dabf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_3:s11L7 s11d7_3:=s11g7 (s11h 1538 760 [0x14ea018c0298137e99a181b03d83336ae17d8c27133123fb12ec65d97ea8b016310573304206669415603c68e0d74be8cce861194c184e4a42e565ab99a41e2bd60ae0fb10c25209f742f398a38d81ec188fadd1f7444efd084e616f2a0d7c5376213311bb10f5b8fd416f88256a03408415f6e8a6e30a60107ee02d8d0c338f,0xc573067449d0abd6e89f959196357655e356c84a1fef95ac238986a3b65dd1da6a127ceb77e4e41a041b18c3f77f212ad2ab52acc41e1912e1440b18c1c7c6df56e0763a9f887d4ea6d60fdc106e848dbf5b3d6df51d06a22eccc4e85d884e663276e210c2ad4a12266622ad42b99890833447c7fea447040bf48e8ccf55c408,0x1f71e70e8b098467ff3102e08e0d51a09b29463560d54e9fc3d411a7508cac99e1b9b49528cafeae38ac0dff0bf3fe23271bfe2333fefbf1cc3d0f60a3fe281a63ee231a71430e889a1c0152f6db54982bceb9e0ca031a6183534b39932709ec3c145ad5eb524a5301543b960265a83f7176675a1762733350fd3f688b18c615,0xbd79c057dd3c8cb3bac7f08f997ffdcbf3fec6f7ea76125ff1a79c84a3d8811fb8c71bccc90c4549d68cdd9bed78c938aabf405d3150ccd388c63434e0a0f145d53d1cc634efb8cdad463412d644fc27390ca231c30a2329573f35d50854915255652fa61cdb8b4a6bcca4b3fae42b96a97598838e0ee1eafff617e8ff8e60d3,0x4b61aec2bb8297598831c53a4a4587dc3b7fc6863b3daee491cb26a594ae616348c7904cb88d3c51f19f1242a918ac9ac8cb422ea6af24b7f6661e5b9109d06bf1b783bc3cfadd118a3dff18dbbbd412865acebf4dbd07338a58734e5027ecb7ebfd33f6436d458a58f567b5d29530c3c65219b570b8e3b87834d85848841bd3,0x8dc540958256e95fe59b567a56aad6dd5de978a55783e12c72fd048bb333b424e2af0157d418c28632f28c4a795b2ce634c79b72bb95d73ea41357920a4ba948a55ab62b322d44bb8a8ef1cff989f74129e52bc19c89f3565459662818e3012327e44b20c04796411ff2c973990a3198faa8f142742ad0ad0abc8b2a2cc0a9d2,0xd00a66c84dae4dd91ae0c60e65f631fd3f3ee31d59ad2271479ea0f6665f666091fd5121e559ec19981615c4c798a5884bba9e43c7d94a576794bd999680df7ff3d00c183efb9ddea4966530269caefd433cde4ea962a9bd59c16ae54fe11d74b292fcffa4920148151792f6450e5105a48da724b3be8e73d24835ec4c243195,0x26154cc3f61979d548fa0efcf289cfa2c9835dcdf18beb09fb084b0e653378c10745818303068ddd3d0ea5ff399910bf4077dc2ea65e94e05dfa8445e4cc4ba40bf10d218bc288517565d6145a0553cff9abff1e64497e7fda14d89ec434cabc2eaea6a287eefc4f4129c82e60db34814ba2b7bb6b5d5ac3f42115506b2ab092,0xc9cac5480512aa55a8874da88fe2dbe9b5a714cfb1762a6942b99808211cce87b1ba9031d42a0a72a2617eb159845f253ff508829f5cc73c532b6427ec74cfb37a4c91cf108dd8c56229c5ea559948c5f883afd3306cead7176270f60509c0dec646598a068651d3b718ced1a442fc046cc86312a254a26279fe17e81441b442,0x1ae2ec5164cc40c66270ba4c280ccc64]) (by decide+kernel)
def s11d7_4:=s11s 64 [0x3eb4290785044c02fda7fa40fe002056f0da1800b70be23f0ad2f99d900425486b10d2104c43382840059219443180ad9646a716422f0608a1002040afcb1e5da728f881f01188704311a3471a8292815a82524206e51a58821684902bd1822840081027f7f620b234136846682d24202e50a1002fc43c7b]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_4:s11L7 s11d7_4:=s11g7 (s11h 1372 1080 [0x672a796a8d7c3a42cf25560ab146b61b6e535f8ff7b569afa43ac1248153551e8b7954d1b045cdd7be5f257bf5183f6554a29b375cf03560ae0a13368ff3e566955a650422df41cf054407ddd9469758c097bd5103771b041bbb5f1143add14414c667d5af72a08113d4c1c42bc12de01e8422de0b3b0d2709c52c946199b30c,0xbdee9dea171188ac9a96b1171656fe3b91c6141ec41299e6bf3f14ccf352b13098aaf8cacb5c10605d81e23b9ee2bc3e96b19582b8a2f8aa1e0862ffb3318308660a1dd3218bf1081e227199f682e79a88c47d077d5ab75c297bb5107a104ccce45ec0f4999809b6b9e23bd433184108414f411dca244a9bab26adca90a2dcca,0x7a4aab1c9131eccc42f4ba54300a774ccd08ab82029b704cd0308496903b211e44195085505455957957e96785b3d5640bac2f7ff9553237d94715d9988bf2394430f8946f2ca51b086f88748952f21bd0153728271b5f314cd07b08cec756077238f667a57d63bab2571b5f3143f32fe44d76fa0c22cd021e67058f852154fb,0xdf50e92fe7105cbfec4e5d10337411afd8482586b90e4cfb10880b334c502817e32ec5d6ab9923f04ed553df5cc618be52fc403130cb0328836928a8f16815b496d354fdb5cd213360e91d8ab71fa606cf5185d8ddabc2a476b5e1aab3ec8e6697620409307b9a04661682b8c23ba4a63898857334bb1020409839a03c4dc649,0xbe1945546ca4c887b9182399a2ae4733057822aa8cd13560ec2130945cf064c9fdc886f72674e64ad510bf1bb23228a8aaa0e3b554491573ed55b5942ff0a8175727343d55b944d58cf69222b4515a35a8a671fab5d7e254ae07401372132966e5b2bf1abbe0abd36d51ddfec4bd1915a15e61a83085707b184689ef042ab557,0xdb45d50c14fb2645bb97505efd4b5d45bb13dc8a097118c361611e8b57176307109ccca650770f5aff34b57dc53c76064b152710fb4513455d7fda2f6aa15c467d9a868ca472ae66976201f667ec8e090319c61f534274ec701a6e2ec42660c1d466c8619996210599a10af04557b184c3a119a2ea4d959e663d99e64945d40,0x2acbaebdaa53e8af754d3d27e47396065ec91d64b52835a116cb5c317135c3553dc17ac5f7d403ee1dcb07decb54e506beba89760b0423697a8a125f59f4ed8550aa85c57aa5f40a05dc102c0e217104a16fa5a6ec51a5641b0356e0899cce69454aa76a47834302d2b8cc3183182094a0547953252e0517ec77b26e5118c2c4,0x418231881a06847a320ca791e4972318e5c932a53298aaa02aaca875e31e6a56cae995965a51771447472b0c7d8ca2460fe2427546a6eaa6ab3aa6bdb052a2520f52345526aca2a8b45719513f7653b253e555ef116cc849eb555ffef7aad683de5133cfdfaad06ee341c3dd86c4baa6]) (by decide+kernel)
def s11d7_5:=s11s 56 [0x186c3440229290fe3f0ad1494fa0886863c2b517ac43e887b09d217a47e15a3729f87910ee7f0ea1fb0d310e63f14940ad60af8710a06020ec11a94c10cdc7e2528c142de1bc001a820e868cbcfe002351df6fef7c32fdf78a4afdf7856afdfb894afc6e49fb80608d04408742440062fc53d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11l7_5:s11L7 s11d7_5:=s11g7 (s11h 1036 1257 [0x8dd0ca698a07370e752fa2fcfc522942e083652fa063839c602ba2894cafd48552356e85d6551182296b32669ccf4ada02f48a072f0c483a6f1b936f041357d5755cec8da8af7127655156a547a4fc8362cc696e3659d96b35cf14b8c61498725c9304e69e324ea968a60a9c0aadaae2a0ebc67159d56d85b996c65187953c63,0x44848181184a54c87c293ca64a994a0862b36aceabe0a406b142cc4b43ad48b6dae48bb12ed8ac08c701cfc039e389749cfc50f6510a50a4a2e797ea02a84a2075f08c63ce2318c7a3df39e7d04bd44c55933694f955c558855c9584b198b32668cd79b138e64b5a256c85d3d4778e5db8c27eaa7365580eae18570465d236ac,0x70b8c7611634c8952f81e80dca79d8559324be582184476e2aeacfb186571221861dfb138a61714c3b9740f52f9a95739d8559125cbebb1dc03c2b8cd2fcf54b50ce692a0b8c76155b4c891860d4ab9cf26497c576223ab7a8676895b4c996ae297c461406253ce38d28460bca6ae63cb09c40026e1007a711590de872b3ab16,0x933b18b3644ea1afa985c4690424026e21212aa83d27e46520542a10151314ad32cb9993aa75c9de4f93f663c513bb977153381ddc08765f6e08cae535d44695a3502fd8503b7905725f338a2c52f9571237276534ae91acb691f61f6a8c2b08ad0a91a644e59cd27194fbcf89ecba176b52fd6503b397624ae0792f86a56ce,0x81e15c46e437b081ac5aa0e2138b3e6607b76eebd8985b84fa89cab8a5f69ed7423b703d3aceb12c790bf45c4d31ea9d96dea47aee2a4d299f4e3c8450613ef0a1703cf84271ddbddc855f955052fc59a3a71d4b953814e154486b51289f785181e3c27beaaf03c380efe40d37d4635459f3303c7aa0505e91ccc48f152fb712,0x8a330435c407df279ec37228e0f5ba848641c4270df10d488ce6eaa4e213b198a1a4b29c028e8b5508d0cd551104a046aa89d450ac303e787b00f8ecf67512057c0f9e116084bb0026e23b71301be2588eb91ccc41325ae29aac245d3b23237d0bb33187758d4bf46f890252acc5ab18a8386f0a300f6e4cf894de07af01e9dd,0x1866612841e981beada9684e82632201ab2ac1caaadab01630100e7799a1ae0748e66bb1198201c1684842ce38a11c92f8815b5419ce354aea9681ab2a209548256d50303fb842c03f7b32ae210665f62ecb7c0feeec2c0fce6e2108cc5b893c]) (by decide+kernel)
def s11_d_7:=((s11d7_0++(s11d7_1++s11d7_2))++(s11d7_3++(s11d7_4++s11d7_5)))
theorem s11_l_7:s11L7 s11_d_7:=(LA (LA s11l7_0 (LA s11l7_1 s11l7_2)) (LA s11l7_3 (LA s11l7_4 s11l7_5)))
def s11_x_7:=toC256 s11_d_7
def s11_d_8:=s11s 32 [0xa480ad025206e4300a00001020cec21282c0f0101e02813004340167023a2e06c020c1a0c804a85c2a09815040233f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s11_l_8:LevelN true s11_T 8 s11_d_8:=levelStep_fast (nx:=s11_x_7) (s11h 1005 56 [0x2031078fdc6c24644420a718398e3c40a147118d218c23c7b3ef42031998c753b704770e3f718271011998c78ee295f82308c6318c6301623182f647318d0fb13c79298b230ee1c7ee082110d38398e3c63183184788afc62717ee7d8840388c3d82663138e3c6318c608c6318c634e2318c6020c7d99c780716ec430538f38f,0x30ae0d38665f4a23c7357e3d8841846113099dfb0c25ce3c54c8949631c889c414aac266811850abf03c47716e30afc62713318f0180c6366fe89646792f6754ee9f736fd087988a24780f7f069c05df83ceba767b040620e3f71bb88d2bf422713318f11091e2105bf8a71853a883f647318c6c1dae88fd8f3131653f912bd8,0xe62318c18d648a7118c3b5d1e8dfbfd5d2e64852233a1463c634d79d73d6484524d4ac52e14bf99ea7929e6b983430538cfd2532a23c73051c41821e4e19114ca0c74a826635e91e29c1b71bcc79b93964835285539c8a2323c73118c6318c60c683a947d8afa8a49f95f31266c88cc0518f1af39a484521553e7f2854c750ff,0x5ff32231b7f11c78f9922548a526d4a752a14b653194dd5379539eea81afbf4c9586662c0ee1e52554b198a1911e29cf354355020845aa42d1698ec5913a18b991ebb1850c4e282d11e39a0195d41286584cf91054a9a2a09175043c133017f20d38fd37272477e2478231e19e52432920a4fa95ca63a9a6a86a88afc44e2478,0xea4102a85b361045123c7b10c8c340aa482663615f938a1d11e29ccd3a51a4fd3526e509f4d49374906bdb164a6828c82aa3ea9caa10f5c9444e3f4c499907bc83cc3bf891e081a1475d2de66cd79f92134a5e281fca8c2a64ac202662478a71abf118c60c1821d2523d1f7514959f11df91cc4b49f96b29f8d33a724e595c66,0x1909d0a48a7faa9058641114a05883f8afd3a321148c74e17241e60692891e83a2d1d084a4d29e49480c74e9fcb0d7249320c3320d427d55f88b950123cb3350d46132609ca49296415a90447a83094451389891c]) s11_cfg s11_l_7 rfl (by decide+kernel)
def s11_x_8:=toC256 s11_d_8
def s11_d_9:=s11s 1 [0xff]
theorem s11_l_9:LevelN true s11_T 9 s11_d_9:=levelStep_fast (nx:=s11_x_8) (s11h 18 56 [0x46318c6318c6afc46318c63]) s11_cfg s11_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L:LowN true s11_R s11_T 10:=lowSearch s11_B s11_l_9 (by decide+kernel)

def s12_T:Nat:=0x3da03da03da03da
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s12_B s6_B s6_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x1111111111111111,3,[2,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
def s12_C:=uC [0x40060080080005]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,16,64,0x80,0x100,0x200]
def s12_QM:List Nat:=[1,4,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 5 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65541,7) else (65538,7)) else (65540,6)) else (65539,5)) else (65544,4)) else (bif bt v 3 then (65537,4) else (7,4))) else (1,2)) else (0,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 2 [0x49a9908314d14f3e9]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 8 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
def s12_x_3:=toC256 s12_d_3
def s12_d_4:=s12s 10 [0xe00089b24d433f3d08314f5924d3e29e6df1fb06caddf]
theorem s12_l_4:LevelN true s12_T 4 s12_d_4:=levelStep_fast (nx:=s12_x_3) (s12h 17 8 [0x3fa5b6f223d]) s12_cfg s12_l_3 rfl (by decide+kernel)
def s12_x_4:=toC256 s12_d_4
def s12_d_5:=s12s 9 [0xa000050023ed83f420c320b9f]
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nx:=s12_x_4) (s12h 57 8 [0xf1a5e37444a186f95aed8ec5f97936b5b52]) s12_cfg s12_l_4 rfl (by decide+kernel)
def s12_x_5:=toC256 s12_d_5
def s12_d_6:=s12s 1 [0x7f]
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nx:=s12_x_5) (s12h 7 8 [0x1dd6ee]) s12_cfg s12_l_5 rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 7:=lowSearch s12_B s12_l_6 (by decide+kernel)

def s13_T:Nat:=0x8bf08bf08bf08bf0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s13_B s1_B s1_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x5555555555555555,4,[2,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
def s13_C:=uC [0x60080080004]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s13_QM:List Nat:=[1,2,4,8,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 4 0xff 0x100 0x101010101010101 0xffffffffffffffff s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 3 [0x1800813e59b]
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nx:=[]) (s13h 3 7 [0x423]) s13_cfg (LevelN_nil true s13_T 3) rfl (by decide+kernel)
def s13_x_4:=toC256 s13_d_4
def s13_d_5:=s13s 1 [0x7f]
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nx:=s13_x_4) (s13h 5 7 [0x372]) s13_cfg s13_l_4 rfl (by decide+kernel)
theorem s13_L:LowN true s13_R s13_T 6:=lowSearch s13_B s13_l_5 (by decide+kernel)

def s14_T:Nat:=0x7f007f007f007f0
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],false):=mkSlice (w:=1) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400]
def s14_QM:List Nat:=[1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_4:=s14s 1 [0x7f]
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 3) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 5:=lowSearch s14_B s14_l_4 (by decide+kernel)

def s15_T:Nat:=0xacfcacfcacfcacfc
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s15_B s6_B s6_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s15_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 63 64 0x41041041041041 0xfffffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [0x7f]
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 4:=lowSearch s15_B s15_l_3 (by decide+kernel)

def s16_T:Nat:=0x606060606060606
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,2],[0,3,4,5,6,7])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4]
def s16_QM:List Nat:=[1,8,16,32,64,0x80]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 63 64 65 0xfff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in3 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [63]
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 4:=lowSearch s16_B s16_l_3 (by decide+kernel)

def s17_T:Nat:=0x1fb38c001fb38c
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xf000f000f000f0,5,[0,1,4],false):=mkSlice (w:=4) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s17_B s14_B s14_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xcccc0000cccc,3,[3,2,0],true):=mkSlice (w:=2) s17_B s6_B s6_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0xa0a00000a0a,3,[1,3],false):=mkSlice (w:=1) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0x101010101010101,3,[3,4],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0xffff0000ffff,6,[0,2,3,1],false):=mkSlice (w:=0) s17_B s13_B s13_L (by decide+kernel)
theorem s17_s_7:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,7,[0,3,1,4],false):=mkSlice (w:=4) s17_B s3_B s3_L (by decide+kernel)
theorem s17_s_8:SliceProp true s17_R s17_T (0xcccccccccccccccc,4,[4,3,2,0],true):=mkSlice (w:=2) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_9:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s17_B s12_B s12_L (by decide+kernel)
theorem s17_s_10:SliceProp true s17_R s17_T (0x3030303030303030,4,[3,0,4],false):=mkSlice (w:=4) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_11:SliceProp true s17_R s17_T (0x8888888888888888,3,[4,3,2],true):=mkSlice (w:=3) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_12:SliceProp true s17_R s17_T (0x555500005555,4,[3,2,1],false):=mkSlice (w:=0) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_13:SliceProp true s17_R s17_T (0x50500000505,3,[1,3],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_14:SliceProp true s17_R s17_T (0x2222222222222222,4,[3,2,4],false):=mkSlice (w:=1) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_15:SliceProp true s17_R s17_T (0x505050505050505,4,[1,4,3],false):=mkSlice (w:=0) s17_B s8_B s8_L (by decide+kernel)
theorem s17_s_16:SliceProp true s17_R s17_T (0x5050505050505050,4,[3,4,1],false):=mkSlice (w:=4) s17_B s16_B s16_L (by decide+kernel)
theorem s17_s_17:SliceProp true s17_R s17_T (0x5555555555555555,6,[4,2,3,1],false):=mkSlice (w:=0) s17_B s10_B s10_L (by decide+kernel)
theorem s17_s_18:SliceProp true s17_R s17_T (0x55005500550055,3,[4,1,2],false):=mkSlice (w:=0) s17_B s6_B s6_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x202020202020202,3,[3,4],false),(0xf000f000f000f0,5,[0,1,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccc0000cccc,3,[3,2,0],true),(0xa0a00000a0a,3,[1,3],false),(0x101010101010101,3,[3,4],false),(0xffff0000ffff,6,[0,2,3,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,3,1,4],false),(0xcccccccccccccccc,4,[4,3,2,0],true),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x3030303030303030,4,[3,0,4],false),(0x8888888888888888,3,[4,3,2],true),(0x555500005555,4,[3,2,1],false),(0x50500000505,3,[1,3],false),(0x2222222222222222,4,[3,2,4],false),(0x505050505050505,4,[1,4,3],false),(0x5050505050505050,4,[3,4,1],false),(0x5555555555555555,6,[4,2,3,1],false),(0x55005500550055,3,[4,1,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
 · exact s17_s_3
 · exact s17_s_4
 · exact s17_s_5
 · exact s17_s_6
 · exact s17_s_7
 · exact s17_s_8
 · exact s17_s_9
 · exact s17_s_10
 · exact s17_s_11
 · exact s17_s_12
 · exact s17_s_13
 · exact s17_s_14
 · exact s17_s_15
 · exact s17_s_16
 · exact s17_s_17
 · exact s17_s_18
def s17_C:=uC [0x486208301102003c4486050480e01a3164180600910620220e4040380b014302424040c490700c0140200300420a404008001b]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[2,3,7,8,9,12,13,15,16,17,18,19,20],[0,1,4,5,6,10,11,14,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[4,8,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000]
def s17_QM:List Nat:=[1,2,16,32,64,0x400,0x800,0x4000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=toC16 s17_t.cuts
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 27 0x7ffff 0x80000 (ofL [0x200004000080001,0x40000800010000,0x8000100002000,0x1000020000400]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65544,5)) else (bif bt v 4 then (65539,5) else (10,5))) else (bif bt v 3 then (65537,4) else (12,4))) else (bif bt v 2 then (bif bt v 3 then (7,4) else (2,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (1,3)) else (0,2)))
def s17s:=Packed.states g_in5 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_4:=s17s 1 [0x440bb]
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nx:=[]) (s17h 0 30 [0]) s17_cfg (LevelN_nil true s17_T 3) rfl (by decide+kernel)
def s17_x_4:=toC256 s17_d_4
def s17_d_5:=s17s 4 [0x5096294283b13a76a0ab76254297d]
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nx:=s17_x_4) (s17h 2 30 [0x6b]) s17_cfg s17_l_4 rfl (by decide+kernel)
def s17_x_5:=toC256 s17_d_5
def s17_d_6:=s17s 17 [0x1a5094629450723a962748870e1a0a14afda5055bb129f4d04f2ee21444185071fb15a1a0887b]
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nx:=s17_x_5) (s17h 113 30 [0x35408148910c76977b5e38430c60e62cf5211a5651f0688637c39562e52da3257f0c2a56d063df86050860850838d1082f18be2b89b4507c5137641b71683e2ec2]) s17_cfg s17_l_5 rfl (by decide+kernel)
def s17_x_6:=toC256 s17_d_6
def s17_d_7:=s17s 5 [0x75218ac1a083c043f]
theorem s17_l_7:LevelN true s17_T 7 s17_d_7:=levelStep_fast (nx:=s17_x_6) (s17h 84 30 [0x155bef5a436715c42821254dcac1c2d114f1b1a129eb70e0386c6a89d6182589620f771e1d021fb710be2284]) s17_cfg s17_l_6 rfl (by decide+kernel)
def s17_x_7:=toC256 s17_d_7
def s17_d_8:=s17s 1 [0xff]
theorem s17_l_8:LevelN true s17_T 8 s17_d_8:=levelStep_fast (nx:=s17_x_7) (s17h 14 30 [0x562b8f3bd43756]) s17_cfg s17_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L:LowN true s17_R s17_T 9:=lowSearch s17_B s17_l_8 (by decide+kernel)

def s18_T:Nat:=0x3cfdada03cfdada
def s18_R:List Nat:=[0,1,2,3,4]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,0,4),(3,18,26),(4,0,16)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff00ff00ff00ff00,7,[0,1,2,4],false):=mkSlice (w:=8) s18_B s12_B s12_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff00ff00ff00ff00,7,[0,1,2,4],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[1,3,4,6,7,9,11,12,14,15,16,17,18,19,22,23,24,25],[0,2,5,8,10,13,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,16,64,0x80,0x200,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s18_QM:List Nat:=[1,4,32,0x100,0x400,0x2000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s18_C16:=toC16 s18_t.cuts
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in5 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_7:=s18s 1 [0xff]
theorem s18_l_7:LevelN true s18_T 7 s18_d_7:=levelStep_fast (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 6) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L:LowN true s18_R s18_T 8:=lowSearch s18_B s18_l_7 (by decide+kernel)

def s19_T:Nat:=0x88bfff0088bfff00
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,22,23),(1,20,22),(2,18,22),(3,0,8),(4,0,16)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s19_B s13_B s13_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[8,9,10,11,12,13,14,15,16,17,18,19,20,21,23,27,31],[0,1,2,3,4,5,6,7,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s19_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_6:=s19s 1 [0xff]
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L:LowN true s19_R s19_T 7:=lowSearch s19_B s19_l_6 (by decide+kernel)

def s20_T:Nat:=0x18fafafa18fafafa
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s20_B s4_B s4_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xff00ff00ff00ff00,6,[0,1,2,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,21,22,23,27,28],[0,2,8,10,16,18,24,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x10000000]
def s20_QM:List Nat:=[1,4,0x100,0x400,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 0xfff 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 1 [0xff]
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 5) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 7:=lowSearch s20_B s20_l_6 (by decide+kernel)

def s21_T:Nat:=0xacecacecacecacec
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide+kernel)
def s21_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s21_QM:List Nat:=[1,2,16,0x100,0x200,0x1000,0x4000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [0x7f]
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nx:=[]) (s21h 0 3 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 4:=lowSearch s21_B s21_l_3 (by decide+kernel)

def s22_T:Nat:=0xacccacccacccaccc
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s22_B s1_B s1_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def s22_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x4000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 0xff 0x100 0x101010101010101 0xffffffffffffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [0x7f]
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 4:=lowSearch s22_B s22_l_3 (by decide+kernel)

def s23_T:Nat:=0xaaecaaecaaecaaec
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
def s23_Z:List SliceD:=[]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=fun _ h=>by cases h
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide)) (by decide+kernel)
def s23_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s23_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [0x7f]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 3 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 4:=lowSearch s23_B s23_l_3 (by decide+kernel)

def s24_T:Nat:=0xaaccecccaacceccc
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,9,25)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s24_B s21_B s21_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[2,3,6,7,10,11,13,14,15,18,19,22,23,25,27,29,31],[0,1,4,5,8,9,12,16,17,20,21,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s24_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def s24_C16:=toC16 s24_t.cuts
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [0xff]
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nx:=[]) (s24h 8 6 [0x94]) s24_cfg (LevelN_nil true s24_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L:LowN true s24_R s24_T 6:=lowSearch s24_B s24_l_5 (by decide+kernel)

def s25_T:Nat:=0xaea0aea0aea0aea
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s25_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [0x7f]
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nx:=[]) (s25h 0 3 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl (by decide+kernel)
theorem s25_L:LowN true s25_R s25_T 4:=lowSearch s25_B s25_l_3 (by decide+kernel)

def s26_T:Nat:=0x88f088f088f088f0
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s26_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s26_C16:=toC16 s26_t.cuts
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x7f]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
theorem s26_L:LowN true s26_R s26_T 4:=lowSearch s26_B s26_l_3 (by decide+kernel)

def s27_T:Nat:=0x88f0faf088f0faf0
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,8,9),(1,25,27),(2,0,4),(3,1,9),(4,9,25)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s27_B s15_B s15_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s27_B s26_B s26_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0x3333333333333333,4,[2,0,3,4],false):=mkSlice (w:=0) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s27_B s21_B s21_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0x3333333333333333,4,[2,0,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
def s27_C:=uC [0x60080080004]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[4,5,6,7,9,11,12,13,14,15,20,21,22,23,27,31],[0,1,2,3,8,10,16,17,18,19,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def s27_QM:List Nat:=[1,2,4,8,0x100,0x400,0x10000,0x20000,0x40000,0x80000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 4 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (bif bt v 1 then (2,2) else (0,2)))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x569a4d]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 7 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
def s27_x_3:=toC256 s27_d_3
def s27_d_4:=s27s 2 [0x2b47cd3d]
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nx:=s27_x_3) (s27h 2 7 [13]) s27_cfg s27_l_3 rfl (by decide+kernel)
def s27_x_4:=toC256 s27_d_4
def s27_d_5:=s27s 1 [0xff]
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nx:=s27_x_4) (s27h 7 7 [0x2426d]) s27_cfg s27_l_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L:LowN true s27_R s27_T 6:=lowSearch s27_B s27_l_5 (by decide+kernel)

def s28_T:Nat:=0x8ff08ff08ff08ff0
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,14,15),(1,13,15),(2,0,4),(3,0,8)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s28_B s5_B s5_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s28_s_0
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[4,5,6,7,8,9,10,11,15],[0,1,2,3,12,13,14])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[16,32,64,0x80,0x100,0x200,0x400,0x800,0x8000]
def s28_QM:List Nat:=[1,2,4,8,0x1000,0x2000,0x4000]
def s28_C16:=toC16 s28_t.cuts
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 1 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_4:=s28s 1 [0x7f]
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nx:=[]) (s28h 0 4 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl (by decide+kernel)
theorem s28_L:LowN true s28_R s28_T 5:=lowSearch s28_B s28_l_4 (by decide+kernel)

def s29_T:Nat:=0x2eee2eee2eee2eee
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s29_B s6_B s6_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s29_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 63 64 0x41041041041041 0xfffffffffffffff s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [0x7f]
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl (by decide+kernel)
theorem s29_L:LowN true s29_R s29_T 4:=lowSearch s29_B s29_l_3 (by decide+kernel)

def stop_T:Nat:=0x1ac333cbbbc333c
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,22,23),(1,0,2),(2,0,4),(3,0,8),(4,7,23),(5,20,52)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0x505,3,[1,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xaa00000000,3,[1,2],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x550000,3,[1,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0x3333000000000000,5,[0,2,3],false):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0xff00ff00000000,6,[0,4,1,2],false):=mkSlice (w:=32) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,6,[5,1,2,4,0],true):=mkSlice (w:=8) stop_B s24_B s24_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,6,[5,3,1,4,0],true):=mkSlice (w:=4) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xff0000,4,[0,1,2],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x3333333300000000,6,[2,0,3,4],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0xf0000000f000000,3,[5,1,0],true):=mkSlice (w:=24) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xa000a000a000a00,3,[5,1,4],true):=mkSlice (w:=9) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xf0f0f0f,5,[0,4,1,3],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xf000f000f000f000,4,[5,1,4,0],true):=mkSlice (w:=12) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0xa0a,3,[1,3],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[1,0,3,5],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x55005500550055,5,[4,5,1,2],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0xf000f000f000f0,4,[1,5,4,0],true):=mkSlice (w:=4) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xaa,3,[1,2],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0xaa00aa00000000,4,[4,1,2],false):=mkSlice (w:=33) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0x5500000000,3,[1,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0x505000000000000,3,[1,3],false):=mkSlice (w:=48) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0xf000f000f000f00,4,[5,1,0,4],true):=mkSlice (w:=8) stop_B s22_B s22_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[5,1,4],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xf000f000000000,3,[1,4,0],true):=mkSlice (w:=36) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0x5555555500000000,6,[3,4,1,2],false):=mkSlice (w:=32) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[3,1,4],true):=mkSlice (w:=37) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0x5555000055550000,6,[3,5,1,2],false):=mkSlice (w:=16) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,4,[3,5,1,4],true):=mkSlice (w:=5) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,7,[2,4,1,3],false):=mkSlice (w:=33) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0x1111111111111111,4,[3,2,4,5],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xff00ff,5,[0,4,1,2],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x2222000022220000,3,[2,3,5],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0x1111000011110000,3,[3,2,5],false):=mkSlice (w:=16) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0x55000000550000,4,[1,5,2],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xaa00aa,4,[4,1,2],false):=mkSlice (w:=1) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaa,4,[2,3,1],false):=mkSlice (w:=1) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0x2222222222222222,4,[2,3,4,5],false):=mkSlice (w:=1) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0f0f0f000000000,4,[3,1,4,0],true):=mkSlice (w:=36) stop_B s15_B s15_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0xa0a00000000,3,[1,3],false):=mkSlice (w:=33) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0xf0f000000000000,4,[1,0,3],false):=mkSlice (w:=48) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[0,4,1,3],false):=mkSlice (w:=32) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,4,1,5,3],false):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0x3333000033330000,6,[2,0,3,5],false):=mkSlice (w:=16) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0x55005500000000,4,[1,4,2],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[0,4,5,1,2],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
theorem stop_s_46:SliceProp true stop_R stop_T (0x1111111100000000,3,[3,2,4],false):=mkSlice (w:=32) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f0000,4,[0,1,3],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_48:SliceProp true stop_R stop_T (0x2222222200000000,3,[2,3,4],false):=mkSlice (w:=33) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_49:SliceProp true stop_R stop_T (0xffffffff00000000,9,[0,2,4,1,3],false):=mkSlice (w:=32) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_50:SliceProp true stop_R stop_T (0x50500000000,3,[1,3],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_51:SliceProp true stop_R stop_T (85,3,[1,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_52:SliceProp true stop_R stop_T (0x3333333333333333,7,[2,0,3,4,5],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_53:SliceProp true stop_R stop_T (0x55550000,4,[2,3,1],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_54:SliceProp true stop_R stop_T (0x5050000,3,[1,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_55:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[1,4,3],false):=mkSlice (w:=33) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_56:SliceProp true stop_R stop_T (0xffff0000ffff0000,10,[0,1,2,3,5],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_57:SliceProp true stop_R stop_T (0xa0a00000a0a0000,3,[1,3,5],false):=mkSlice (w:=17) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_58:SliceProp true stop_R stop_T (0xffff000000000000,7,[0,1,2,3],false):=mkSlice (w:=48) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_59:SliceProp true stop_R stop_T (0xff000000000000,3,[0,1,2],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x505,3,[1,3],false),(0xaa00000000,3,[1,2],false),(0x550000,3,[1,2],false),(0xa0a0a0a0a0a0a0a,6,[1,4,3,5],false),(0x3333000000000000,5,[0,2,3],false),(0xff00ff00000000,6,[0,4,1,2],false),(0xff00ff00ff00ff00,6,[5,1,2,4,0],true),(0xf0f0f0f0f0f0f0f0,6,[5,3,1,4,0],true),(0xff0000,4,[0,1,2],false),(0x3333333300000000,6,[2,0,3,4],false),(0xf0000000f000000,3,[5,1,0],true),(0xa000a000a000a00,3,[5,1,4],true),(0xf0f0f0f,5,[0,4,1,3],false),(0xf000f000f000f000,4,[5,1,4,0],true),(0xa0a,3,[1,3],false),(0xf0f00000f0f0000,6,[1,0,3,5],false),(0x55005500550055,5,[4,5,1,2],false),(0xf000f000f000f0,4,[1,5,4,0],true),(0xaa,3,[1,2],false),(0xaa00aa00000000,4,[4,1,2],false),(0x5500000000,3,[1,2],false),(0x505000000000000,3,[1,3],false),(0xf000f000f000f00,4,[5,1,0,4],true),(0xa000a000a000a000,3,[5,1,4],true),(0xf000f000000000,3,[1,4,0],true),(0x5555555500000000,6,[3,4,1,2],false),(0xa0a0a0a000000000,3,[3,1,4],true),(0x5555000055550000,6,[3,5,1,2],false),(0xa0a0a0a0a0a0a0a0,4,[3,5,1,4],true),(0xaaaaaaaa00000000,7,[2,4,1,3],false),(0x1111111111111111,4,[3,2,4,5],false),(0xff00ff,5,[0,4,1,2],false),(0x2222000022220000,3,[2,3,5],false),(0x1111000011110000,3,[3,2,5],false),(0x55000000550000,4,[1,5,2],false),(0xaa00aa,4,[4,1,2],false),(0xaaaa,4,[2,3,1],false),(0x2222222222222222,4,[2,3,4,5],false),(0xf0f0f0f000000000,4,[3,1,4,0],true),(0xa0a00000000,3,[1,3],false),(0xf0f000000000000,4,[1,0,3],false),(0xf0f0f0f00000000,5,[0,4,1,3],false),(0xaaaaaaaaaaaaaaaa,8,[2,4,1,5,3],false),(0x3333000033330000,6,[2,0,3,5],false),(0x55005500000000,4,[1,4,2],false),(0xff00ff00ff00ff,7,[0,4,5,1,2],false),(0x1111111100000000,3,[3,2,4],false),(0xf0f0000,4,[0,1,3],false),(0x2222222200000000,3,[2,3,4],false),(0xffffffff00000000,9,[0,2,4,1,3],false),(0x50500000000,3,[1,3],false),(85,3,[1,2],false),(0x3333333333333333,7,[2,0,3,4,5],false),(0x55550000,4,[2,3,1],false),(0x5050000,3,[1,3],false),(0xa0a0a0a00000000,4,[1,4,3],false),(0xffff0000ffff0000,10,[0,1,2,3,5],false),(0xa0a00000a0a0000,3,[1,3,5],false),(0xffff000000000000,7,[0,1,2,3],false),(0xff000000000000,3,[0,1,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_58
 · exact stop_s_59
def stop_C:=uC [0x819340660c862c8288190f10720840a4c44009590512a11218143a0c01788112b18923a0b883c9682b1062082024741608092b2092540a44008182804e09812824046088108201032063024740f81e1012120740e01b03420a4100c81802e0580a8140260480881001e0380680c0160280480800e018028040060080080045,0x188c313111420145442c30a8c42586251c0c490b8c1338014205462428506312ce00586251c0c9080a1d00c10540801c20a8100506251c10a0c4a3820626212c41a8c4620829028c32311032560dc40c8488a102a3106c40a30a8c41a88010f215185462204424834988c293118a23a4184b440c8e8cb102a3122,0x62e312100ce0c5c6242099c0cb082a38097189470322206874850a006259c0c48c023809518947042850e312ce06548191883918020c40e41841ca14a006259c0880c0a1d18020e508506312ce06244151c10c0ca882b3818520646250e500312ce0854619188ca882a382872831896702004242548351890c08a8c03381b,0x18920c47043422a300ce062483d1c1421400c4b3821428418967012a3168e0c5c4146019c18290a0c4b3811518747060032a20ace0450a3c8159890b1400c4b381821894703163128e0c1c6244159c08b0c2a3811518047031642e304ce0850a186259c0c48828c13381891051806703122028e025c8351888391d18,0x858a0c6259c0c488290b8c143821418910167043031220ace04546111c0c498b8828c043821628718967060632a20ace005c6251c0c38ca883b3831718910767042e3128e0c006244159c04a0c4a3819410547032831220ace0250835189058c4a3830018910767043031220ece0c0c6244159c0cb0c4882b3816,0x29918610067043431220ece08686244159c10a0c2a3828328018967042c3128e0c5c6144019c10c0ca883b3810621718267062e312310ce02548311c08c9400c4b3818927002e30a8e041c6251c147940102b3118718547002a3128e065861c4159c08290b8c133819710547030447446461c41d9c14c8830c033818,0x18b8c4841b3818718947032e2068e04546151c00b882a383071951056701043128e04186251c18310a0c4b3809919710367042e30a8e0850a146259c14d8c5082b3811909518067031230a8e06644142099c18b8c28c233828528318967020a2028e00544151c08c8ca040b3821410547042e3048e065440d1c10b882a3819,0x10c1428c4b381191871056703063128e0c5c6146019c18b8828c1b3820c18910567030a2028e080c6251c0c308a8c033811718747031420a8e00504151c0c1082a3808018947022830a8e06004151c10d9410c4b3808318947030a20a8e0c0c62441d9c0c30c4a3818710547062e312308ce06144546019c04a8c023819,0x6544011c1838c48c2b382071894703124088e060c4151c0c513811909518367033212a200ce06546504159c0810c2a3810718747043032a206ce00506151c10d9430c4b38095100470132316312ce062c9c0808c323810127031430a8e06242051c1cd8ca8ca082c3818b10547041e31220ace08006251c0c48c22381a,0x1829040c4b381811054703123108e06009c0c113809518847030e4e062c4191c04113810227010420a8e02646286159c08088323818210647002c20a8e04149c08a90623811508047062c41820ace06149c082840a3811718547032a20e8e0c2ca148319c0830c023830318918067050c500312ce0860a046259c0c58c2a381d,0x30630a8e020c9c08288123820c2702063128e06542091c0800c2a3811518347032a2088e00586151c18a0c4882b3811508247030a1028e02546291c1419410c4b3808218547020430c8e0c1c6246019c0ca883238197196105670628312102ce061c6291c08a8c32381990951036703123028e06244091c1838c4880b381b,0xc313821628518967050a508312ce02009c1018c2a382031054702004e06109c0830812381062703104e060c4191c0c290623820f10547041820a8e08686544159c10593809921718967041e4e0624a146219c0c19383001891036703124108e06006151c0c493a18610047020e30a8e08506144059c1439430c4b381d,0x41860a4103130e02584051c04b8c5a3820010547020a4a86044191c00a8c2a3818218547012a4108e060862d1c18388a8c3b3801b2171896703024e02049c10c140882b382002703083148e026462c4159c0ca90423820327041620a8e062485c6199c0c484a881b3810727051631230ace06246502059c04a8c1a381b,0x1000c2a38214287280189870132500312ce08209c10213830b18510767020630a8e06146211c038305115180670418410312ce08504051c0c18c323818018647032a1008e06286191c0c4943880b3818518147023232e104ce0664a0c6259c18b8c490233820b18547012a3048e062485c20d9c0cd14290433819,0x10b8c323818118647022e3008e0c146246019c0c2907a3830328518967073650a5083130e046465c80d9c14d8c58c2b3809510347041850a312ce06582051c14d8c40c2b3830028518967003242e312ce040c9c08213818b28718967030a4108e04546091c0818c323810511518067040e4e08506184059c10a082880b3819,0x8504184059c08d04a8c033811919720467060031220cce08308211c1838c488333809618147031232e206ce06244542019c08b040a3820c287189670132416312ce06246544199c04a88123830611518067032c30a20ace06244542099c0c488a8c333819418510567060831220ace0264a0c6259c0c48cb040b3816,0x60a410400ce0a04a006259c14384c9400c4c3819520b47032a4088e0e6ca14a006261c0cb84123831520c10567031630c8e04184546019c1818c48c133821708347023232e100ce06006051c0c40c323829918a18467061630a20ace085c6291c1079438c4b3811919708367041850a410ce0468a1c6259c08b8c223817,0x60a32e416ce046825460d9c08a90223820720047032e1068e061485c6099c1838c48c333819618b10567020a12a304ce045420d1c184906082b3828b18a18567031232e106ce06502051c0cb88023820b28718967013232e200ce086865441d9c10c1448c2b3830718918267020a22a306ce0a646186019c0c48cb88333817,0x30418918067033420a104ce06644542019c08a907a3809520f47032c2028e065420d1c00c1438c4b3821718847030a32e206ce0a1ca046259c1801448c2b3821418a10167060a32a206ce06586544159c04a905a3821718b47060031230ace06544091c1828cb88133810523a53220c306ce0c146504059c0c508a8c233818,0x60e312104ce08606246159c04c8c58c533820720c47030a32a20ece065c41d1c10c0c488333828628318967031222a408ce065c8211c08b0c0a3820f20c47032e20c8e060860d1c10d9410c2b3828928818567003650c312ce026ca006259c1858ca882b3821428428018987060651230ace06086191c1838c4883b3817,0x50650420ace061445c6019c140940082b381970804704283168e0a04a006159c0cb905a3818910508267032e4088e046825483d9c10a143080b3820b18a47062e30a206ce065c4111c0cc88a90233819410147032e2048e0a648206159c10a1838c4880c3818619510367030a32a206ce060062d1c1800c4880b3817,0x6506142059c0c508a8c333819911508367030c42e304ce0e6ca04a004161c1078c5a3809b19710367003250e312ce061865c40d9c18b8c08c033821710747043031230cce0c0c6244199c14c8c3081b3809921418b67030a32e104ce06682544099c0c308b8c03382872821896704064188e026465c8219c0cc88a84133816,0x2646286199c0cd04a88033830430318910587020a22a104ce02544051c10b84123819a09520b67042e30e8e0a1c464a006261c0c28c223829b20818567060c32a206ce0e1c62485c60a1c1820c4880b3828328218567013232e406ce04046291c1838c4881b38095203470430312106ce0064a186259c0c58ca88333816,0x60c4011c10a0c3a3819910508167022a4068e085c4091c0c58c523801b287189670232300206ce085c6011c18b8c48c3b3828b28a18567060631230ace0c2c6142099c0ca901a3818519710767023412a304ce0664a1c4059c1cd9449440c2c3819618508167023250e302ce0c1c65441d9c10b1439400c4c3816,0xc106246219c1cc9439430c4c38116105081670316508312ce0a2c61c6159c0c00ca881b38187186470608312206ce06644184059c0cb140882b3820020847032e4068e062465420d9c10b88023819a11608167062e30a306ce040c6011c0c488a841b3830018918667033412a206ce083062d1c10c1820c4882c3816,0x4c9410c4b3819718a10567023250030ace066441460d9c10a1448c2b3819528010567033220a406ce08506544159c1858c2840b3819528310567033212a314ce0a24a0c6159c0cd082840b3819710147073650250030b0e0c5c4146099c0cd082880b3801a28718967042e50e312ce0e6ca04a006261c1838c48c433815,0x30730019510587030a50e202ce0a2ca006159c0c28ca84133838330521418987042831220ace0c24a148319c1829060c4b3831f1941891058704285085063130e0c7c858a146261c1839408c4b3809b28318967043632c102ce06644148019c14d907882b3820828718967062e30a204ce0a24a006159c14c8c3882b3814,0x30921418567030a22a104ce02646584159c0cc90a082b3828728620d66253020a302ce0c1c6248019c10a0cb082b3819a10520067072e60a3123010e0a6c6504159c08c8c38c2b3818511518367043050e312ce04586142059c18e9431400c4c3839921428618987032831420ace0c106246099c04c8c588333814,0x19a28110567061630a400ce0850c106244061c08c9418c2b3838718919710387012e2028e0c0c6544199c0cc8830c1b3830518910367060e312406ce0c0062420d9c1ca90c0c48c343839b28528420d86233250a410ce06242546019c0c484a8c1b3830718908167020a12a300ce086ca1c6259c08d8c3882b3814,0x1849060c2b3819921710567053641630ace066c8504159c10a1458c2b3831418510567060e312204ce041465c2099c00c8cb082b3818918710767003632c20ace0e14850a1c6261c1438828c0b3830718918367033220c204ce06684144099c18a0c2880b3819928310567060e312302ce0664a084159c1818c484033815,0x1818c484133819628010567031250620ace06142544099c10c1838ca882c3819628210567033220c300ce086c6584159c0cd0828c033819518a10567061630a406ce0a6c61c4159c1800ca88333831418508167041841050e3130e0658a0c4159c0c284a88033818509510367062e30a104ce0c006242059c1459418c2b3815,0xcd0828c1b3810519508267060e62e31220f0e08306246159c08c8c30c1b3821719610567032c41620ace0c2c61460d9c0cd940082b3819928010567003e42e50e3130e06246144159c04b100a2a19b28310567020a12a306ce0e1062485c60a1c0cd941082b3820c19610567070831232e2070e061420d1c1818c48c333815,0x30330019510587032c31420ace0e6ca14a0c6261c14384c9418c4c3818918618067043032c50220b0e0a14a10835988cb082840b3819b21710567033420a406ce06244142059c1061458c2b3830919410567060e6003122070e0660a044159c08c8c30c033819410508167061630a300ce06246146019c0c308a8c1b3814,0xc5cc106246221c1840c2882b3818910518367031430a20ace06244148019c0c38c2882b3819e10511518087073232e32c20b0e06244146059c0c4940082b3811d31718518487053a33420a3010e0e14820a1c6261c0c48c3882b3819a21410510187060e60632a20b0e0870064a1c6261c10c1439408c4c3812,0xe60624a146221c1839818c48c043809e31718918887013862e3123110e0860c1c65441e1c08390329f30018910587050a312202ce0e1c4646502061c0ca0c3882b3830730618918087031233650620b0e0474060a1c6261c10a1439418c4c3841f305304189180a7003a42e50e3130e08506644184061c18b9838c48c443812,0x828c08c033830b18918518087073631250a3110e0c14c106246021c1c38c49428c443818910520367033a20c22a3010e0e1c62425440e1c0cb1838c4882c3838418909510387060a6063123010e0c00c5c62420e1c0c50c3882b3811e31718518487050e4365043130e0624c5c41460a1c1438cc9418c4c3811,0xc7c830a146261c04e9419400c4c383953071891868700ec830e14820a1c6269c0c49818828c043830b30719510587003c62e3121010e086061c65441e1c1c38c48c30c043818910547460630a104ce0c004142059c18e8cb0c3882c3839521818908387042832c31220b0e0e1062441460a1c14384d9400c4c3812,0x107c064060a1c6269c1061458c48c2c3838520c28718987060620a104ce0e10624a146221c1c38c484a8c043821628728318987020a306304ce0c006142059c08298b8c08c043820c283189670430312102ce0c0041460d9c1c39409400c4c3828309928018987033a60631220b0e0a0c264a086261c1818828c033812,0x486251d0cb0ca0c4882c3830b19418508187031232c20a1030e083cc1c6244161c0cf1829040c4c3838718911508287032c33650620b0e041860c6099c1c38c48828c143819430718910587070e31212a3070e04186046019c0cb0c4941882c3810631718118087070e3123281030e0830c1c6244161c08e9800ca88343812,0x38718910518087070831220a3010e0a7c83c6244161c0c48ca082840c3838718919608187080e31220a42e3054e101062441485c60a9c1c18c48828c043839b18928710187072c41831220b0e101c624c5c4146029c2020c498b8828c05383852142841898705381324163130e0a2c2646286161c0c488c8c30c043810,0x860c0c6244161c1cb88c8c3883c3811d01b19610587060c312300ce0658a6c6284161c1818c4903b3838621428718987033e42832c20b0e0a74c186246021c0ca94d8c5082c3830318920467063e4283122030e0c0c62461d9c1818c48c233819e10511508287032c33650020b0e06646504142061c14384d9418c4c3812,0x33450a202ce0a646184059c0cf1428c4880c3821818910367050a30a202ce100c624c5c4146029c10a142880b3839921418610187060c428202ce0e0c62441460a1c1428c5080b382183031891078700e806c068a1c6261c00c80c1438c4c3838018909510387032a32831420b0e0860a144059c0c48cc941882c3813,0x10e0c484a881c3838330928520c87050e516402ca8e1c62460040e1c10c1838c4881c3839921428610187060060831220b0e085026ca0c6261c1839818c4883c3838520c28318987070631230e20f0e0850264a0c6261c18290a080b382082831896704184105063130e0c0cc006244161c0c48c0081b3811,0x62e6063124090e0258825150c390521a30318910787041850e5063130e0820a1ca0c6261c1061041439418c4d3807]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[2,3,4,5,8,9,12,13,18,19,20,21,23,24,25,27,28,29,31,34,35,36,37,40,41,44,45,50,51,53,55,56],[0,1,6,7,10,11,14,15,16,17,22,26,30,32,33,38,39,42,43,46,47,48,49,52,54,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[4,8,16,32,0x100,0x200,0x1000,0x2000,0x40000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x80000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x100000000000,0x200000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x100000000000000]
def stop_QM:List Nat:=[1,2,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x400000,0x4000000,0x40000000,0x100000000,0x200000000,0x4000000000,0x8000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x40000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (76,10) else (74,10)) else (bif bt v 9 then (72,10) else (71,10))) else (bif bt v 8 then (bif bt v 9 then (68,10) else (65,10)) else (bif bt v 9 then (64,10) else (63,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (61,10) else (60,10)) else (bif bt v 9 then (58,10) else (57,10))) else (bif bt v 8 then (bif bt v 9 then (55,10) else (53,10)) else (bif bt v 9 then (50,10) else (46,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (42,10) else (11,10)) else (62,9)) else (bif bt v 8 then (59,9) else (56,9))) else (bif bt v 7 then (bif bt v 8 then (52,9) else (51,9)) else (bif bt v 8 then (49,9) else (48,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (43,9) else (40,9)) else (bif bt v 8 then (39,9) else (37,9))) else (bif bt v 7 then (bif bt v 8 then (36,9) else (31,9)) else (bif bt v 8 then (22,9) else (15,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (5,9) else (4,9)) else (45,8)) else (bif bt v 7 then (44,8) else (38,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (35,8) else (33,8)) else (bif bt v 7 then (30,8) else (29,8))) else (bif bt v 6 then (bif bt v 7 then (27,8) else (26,8)) else (bif bt v 7 then (24,8) else (23,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (21,8) else (19,8)) else (bif bt v 7 then (18,8) else (17,8))) else (bif bt v 6 then (bif bt v 7 then (7,8) else (3,8)) else (65544,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (34,7)) else (bif bt v 6 then (32,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (25,7) else (20,7)) else (bif bt v 6 then (14,7) else (13,7)))) else (bif bt v 4 then (bif bt v 5 then (65542,6) else (65541,6)) else (bif bt v 5 then (65538,6) else (16,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (9,6)) else (bif bt v 5 then (8,6) else (6,6))) else (bif bt v 4 then (65543,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65537,5) else (10,5)) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0xa0928a9116c14108f481444a4885ec834f91]
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nx:=[]) (stoph 0 1015 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
def stop_d_4:=stops 56 [0x685245e87acf874513cfa307c05f59d19e872541a13221c7e87c0c1a1a5e871d42772994475ae2228230c1f045e85f4f864604aca217be87c0457d1389f032009dda0b5b81fee2311ae0a342d2217d7110ff6a22fe11ec151410060f93a2c0823da00f441a7d085609c0c20d682fa7220460fa22185ec834f8a200af4eacf87,0x1d19927713a283eba1f0ca288f41d08fe8a0f598504c0be9f03211fd13222c317d3e8245040183f008fe89911289817d4e1114108f40e8d0960b824afc5ecc1f222582d1288affd047a7088a08f5a0da227760504c043e1d]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=stop_x_3) (stoph 27 1015 [0x264b809e65c5334c2309324f32e02790533209cb8279]) stop_cfg stop_l_3 rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 64 [0xa399d6eef99ce68e0de1160085e30fa4613ec9094ee013518c0d7087cc78046519d8c4b2545cb1e03179f2ab18964a1f2c762f4ba3da2329cc2e50b53684288ca19c739886b0308272895e9d5a07e245a2c39a2b0ead25c015e87a87ea701cd154bb462d087ca668a1fa87cb16126d3054f4aa55d1c9e863034ba393d0c75edd,0x608f20d3e0aa011183f8443047f43e8a2011183f2441047ac001bd106a71441047b041a32e011743f04c61a5b5450acd261822dd22887bdc1a4865898d2b944306ebc7e45de8a204e911841ad05f5a0c2f6b514408c1f24c6106a82f66a62fed2618c1d6a288e5410c302769c]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 40 1015 [0x14d930e2a6098a7932898c733704fdf07597c8b04f82a8a649cbe493c87371609f5cd0262f917]) (by decide+kernel)
def stopd5_1:=stops 64 [0xe13891a86b1e75bba4e263a4845448cfc33c89c4eccf8592422a2467d19e5e96c938a1f2476693622a24610f81d0ff0c3067e09804441e7e0116306c83223b13f0a8d2a6a84786eb450b0cd060dc2a2d6f03fc0183f48a208f60a87f80307e514411ec5530306c832269508f13b62a8bf80307d15dc3aa0823d6004460835395,0x10cd8302d645fc631d43345d444a6e150c75ae5144e2bb85b5aa3d1cf431665131ddc6180de85f4f8b2898eee30a0617be87c072cc32c88a891a875138aee9030c2728a2637404788ed4c31d635089e58ccc2143d0850ebf99a3acf12eb6c4aa449c2433a21860a270552218843]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 83 1021 [0x205e040ec081db86a82205610370be1abc35410332a6206625c040cc3262056102f08158e1aa1c354e1aa70d510274bcb88138409c6ed33e1aa1c357a0a92fd055080fa5cd301023080d8407c2036101708098403d2e02016100b0200e1007070d50e06992664]) (by decide+kernel)
def stopd5_2:=stops 64 [0x49e51751043b8c98ff462ca208771931ff460f965e751209da5d0c2facb288c30ef4506f43927cb24f2610f98ffa4b6887250fa88a08a847a1d4486a87db1834353cea2413b4ba1868536471cc74922307e190c38fd0f8592488c1f46437a1c73e593068681c743e4ba30d965b1d27b31b16b703fc638ca15a261d0ff1860fd9,0x3fc238cb1ca261d0ff60c0b5917f61d25369138aee16d6a8f473d0459944c77718603741a13e2ca263bb8c301bd359448fee1eb45b1cb30cb28ba306dd07b8659f91a1b84476393d0c4d2975e2267]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 70 1020 [0xbe0ea20e6b78837841ac2c419c20d6b78835a5c419c20ce05f0751063082f8418c20ae105f0829805f075105b08298416c85f075105708298415c20a637b79c1d45f075e76a208e104f08258413dc1d4412c2086e76a2096104b08238410c2086c7c7383a822f83a8207ecd2cc]) (by decide+kernel)
def stopd5_3:=stops 64 [0x4460fd1108fe89831288be9f9445040183e0898eee08fe87c2c8d0b82f6b19008bd1fc1218684b04fc248045e8fd110c57e2f66138a289864b05b24315fb5451047b4c8018165944c777047a56517a71914100c0f5b0d961ac580444a3d1382634258299618afc5ecf94cbbc9a51d4b2d8e93db10d58d90794ea230105ad399,0x2826147777453cdcec8c095d7cca263bbbd359141e8836c82c63f3092208f16b3e01fe6060cf80027749133a1feae8bf847a18f50c76c4d331d0088c1f45431d6b2aa262bb85b423cf8551410060fc3e0008f683d6e0be9c64022307e84847f44c18b0c5f4f9248]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 147 1053 [0x9b505f9b55e99ccd1e72e41552e79206aa3353982c587333b1af3cb826299262a66424d53f4cbe72f2fe9e7d3c8a6899bcc9703b982629e4c82992790f2ee995cd16609a3ce13c88b3a8a826e9c262985f32b982649e404c93479e53e600982985a64f3c990970156f259a1e92a1fcc591cd4b9a64f344c8e690099be3993737,0x4cc94162d26622cecaacfecaa7]) (by decide+kernel)
def stopd5_4:=stops 11 [0x9ec83d00ff302d67c3a44ce87f93ba5d17f181413d9842243bb85b4604f8abd199141309d]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 7 1069 [0x53c82999]) (by decide+kernel)
def stop_d_5:=((stopd5_0++stopd5_1)++(stopd5_2++(stopd5_3++stopd5_4)))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA stopl5_0 stopl5_1) (LA stopl5_2 (LA stopl5_3 stopl5_4)))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 64 [0x21469f591d6223116a16204f851a3bc608b0f9cc2ad7d0db4ff92beb1770a73f464ce22309aa290c9a3782201467c758c11b58519c46f1ccf43096c63e5d3af4fa399e8640d744b428d3ebc00399ebc0018434faeb800c0d1c0075e88a55f628d3d8a157627d22757d7f5645489b48994fa0190c434f81015d087cea17e146fd,0x732f0cb3c2d48043e3693e8254e00f9d33c55afb1529fc53844be4ca1569f4727e1864d17c733d0c7742463043e79203268fa14b1821f3c8064b4048a052a7d1ccf430a6bac9]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 52 1015 [0x1c65b8b48c37d4d547fbfb8e8224cd324cd3f7400992684299a76feff36fcfbbbdbf977e63e3c103fdc3c]) (by decide+kernel)
def stopd6_1:=stops 64 [0x8ea399b866ae10f9820bf207c7508cd60282a389c650417e12e7c750160e1f19cc159e954aa6ba6065f4733d0c1bea8f8ba399e8698b742fc837c2ad3ebc0017e1d27cbb16a4222cd0b10928aa6f8b15481db10d47d08960e66e196b86490087ceb15e40a2b51dc324e2968b33386faa5000688869f3ab25844fa393f0ca26df,0x8729f921844be8729e9219045d0c2a2c7cc151f8a89063d0ab3ba1d21143945d0f954844be14a20e908a20a2e815a846ba76e9f88caa47b1ccf4305f8a3e5d22d2ee1152c3e730910a74fa26a8de39ccc302187e5300446a8f]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 42 1017 [0x5bf61b96ca3bcd6094a04c14fbfcdbf2098a61c8f23f9aa82e5bc8f8f0]) (by decide+kernel)
def stopd6_2:=stops 64 [0xc087c570119240f9d5a1a2a0003d43f4f87d93d19352f87a846463b443a43b3080f50fd3e1f0e54bda29f18a91869bc395578868d3cb8e126f37d089dde088418a7c6bf0a687191824041ea1fa7c3f17e917a9bea04db6d2f3848de118309fd5b401a3093e3287ad40fd3e1d8bb2691728babaa423e058f3021e1629f6d8b76f,0x68ac5d8b54d234595c7fcee586919ec8e1eac5c7fc3f5864f6aef457a1fae8ec9ab5dd9a21fba38ffa85643f51ae003d5c5c7fd55cee5c43d08e8f19acae1eae2e772e21e8c6c701196d0f8ae1cacdda0]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 174 1021 [0x7b113e3ea2982e44ccca051312940810848439408a791739cff9818db2a08c0c1733ce2e24240182e1ce24cc5fad431122fdd572e7d444b30fc87951c4d44456a1ab0a92940099c4d47d9a4640a84512736a20b789b342e0ba15bc0a842e5171152aebc454bbab8b50560ac108ce0ea2e5ca]) (by decide+kernel)
def stopd6_3:=stops 64 [0xda3dc2043ab980b03d27cea487b51dc29d5d47359800cda630231cc735a800ceaa3dacea11a003081f9c4733b0c1196c733b0c3156c22ac0c207de5a6531de24aa361727c6d9c115cc0580b93eeb1b21bc22667301e2c1f33c6ba46aa1cdc246f26d3cc328412a7c6d6510f563a3ab615e87ab14643f51f8d30be1ea1faa0f97,0x6273846800c207e651ccbc30464f1ccbc30c64f08c18413b42142263e111c80222a33a21be4413e5f1b637a21a20a1f8018552718b8c11049f400e13e328e67619ad901a763c8e6b30019b4ec3e63]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 68 1029 [0x1ac562b158ac3580b169196e16f0c0ca31204c53409a14c3a522f7ede109869f1750130379dbc113c8bf394b7871550]) (by decide+kernel)
def stopd6_4:=stops 64 [0x3ff031a8770ef7270c708e470ef7270c71868f98e004bc384f99e02dd9547f1be237477001ae8ce3d2115d463e6c84651dc90f68c3e1cc739a8608e551ce6a18610649cab091251c848210b51bc2e59423e6d44921bb848d2248ef1073a1727cda4da711bc230611b9a3e1b47353800cd8e1021d8ce39a9c0067472430214fe7,0x19d1c9286273846800c207e651ccdc3046571ccdc30c55720bd701e4823061dda4004bcf1f33863c71a069ac5cb1cb2595cd358a963986aacaf01378e11dcd351f2c72c94be69a8e9639857595c]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 63 1032 [0x35e7deb4acd6959ad5fb0be1938cc940d1918cca2ab29ae535f5da802649e493469a013320acd609ebd79]) (by decide+kernel)
def stopd6_5:=stops 64 [0xf98dcdc020c13f2765f10044b6673423210f8d60062259f33bc18f588c9378e72d0c11c9a39cb430c342939363949f84fa73845e3043051f384d111ab2844b073270cd1dfc611b3bf8c636714a004035cf997332da34cba599770f30d759d96c3bf660234e860e69f93b2c8b3844b839a9c0066c70810ec670896800e19813a7,0x90a4efd1847277e8c63938a7083929658002787e4eeb33370f304c7663138e8238c4e3a18e026185b008845600e0d3cf84]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 138 1039 [0x2f60261a17b2f6618a790c1304813d77b30f3ac27f606b196e6b0338cb797b76f8192f6e97355d7ea318181f97538cd7f6179596ac53562b013b7cb5708c964bfb2dc63158bd8afd98735609826009e2cd5e5b66ac232d8a5fd08c40db81fdb96fec56e0ac35ebceb]) (by decide+kernel)
def stopd6_6:=stops 64 [0x9ad901735791ccec30465b1ccec30c55b08a0a91840f9e5474bb8548cfab984f846c7c670009994f84f20d9c6046c7e6300cc608f89e3a5239d08a7323ba17b077ae226b410285a1deb401135c9c2297c818d0094c4e11831831f0b30114f1632122f1121804706147027d20059c9e731b8078e4f20a24dc3385870009984fa7,0x65693672e7432d4329cc8051d6839f5dc726e195721993a8f98d4a06547c51bd21dfa411438611c9f17806674cea3e4385fa278d780480861d389eb116a3b8e6761]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 119 1043 [0xac13c82b292eaca13a53ac93f6062970d344ce32ddbff42a0b8262992f96fe7c93d6192faf2b3fced49314dd0c5318cd6090b5862988341940dde90261b7cd61ae76a2f6644214b2818201a28c0c9ca7c750d11f]) (by decide+kernel)
def stopd6_7:=stops 64 [0x9bc01e09c3e670e72054deb23d51dc1421533e3988f9c4e70067340f99535ce2378066b047c2713d669387c3e3ca813e111dc7cc6a54195cc3e27cd63ca711a04d5148c350df71f31a96ced948733371f34ef986a573bbdc65583e799738f88d4a23cd23c523bd23b5770db4df92ae14e9d4e3290f9b33a9082537195cc70fe7,0x141a3a80185692be04305273094193aa9182207ca5004461567ceacde40bb33e88131d66f46e0460f974594223ba289c65e26a8de1eed0223b701da714a7009014408bc46cda713786da7fc95f58bb8539fa502711784d51bc70256e212]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 50 1047 [0x172d07e503f65bd5dde318183c7d4440b48a7415c02aec1d41192ce32dfa4a9c1504f2186098a7e87]) (by decide+kernel)
def stopd6_8:=stops 64 [0x171a572a860dd78fcabf550c89e2a276e6e00c81047ac20d6aaf4741bd3d45102307d1720d357e8b000de8faa6381281da1eec4ece22e50419ada300903b422704e34aea61bae3f2689d4c22dd447bd74dfd10c08c1f94c73330c506c531ce661873dca638335c6689c5c4edcdcea61167060430c272a8e4dc32571828a0cff1,0x12f4ab66a2c11563e61e6e41197445410919f074747ba2dc01a5baabd0c1ac5c5ade07fa27898b5b81fe19ca6882edc1e1b8b907baa8bfb4b8630772a8fab85c3045ba5510f7b83490cb]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 238 1050 [0x35693c4c0d6790e0633ca439e5df9e4ea072d829f7f534d5302b9e49e7911332648e7908e61c2198641314f3e98653fe984b8880ffd8adc15bb4f153ee2b9b62edd53edea9e76f5372c6b916098a6a9ba769a7961564edf32fb2adb0e9fd85721c38ca6eb3176f3d55721ede529fc8b48b49b8b24cd34fcdbccb0fb9d4a2ede9,0x2a013f66b961ea8440b48a7a357683b9f0550dc1374c33ea6e884ccfa9ecf2109a7ccea85266e099be53fd554579f262cccdc5fdcf28399e7cda9ccd79b50ee61ecf3e65441ecc3f9553282311ccc4f987323a6427e]) (by decide+kernel)
def stopd6_9:=stops 64 [0xcb605887ca9de4089d76a4302a6d9c3e4b32f6f7ce197287c2d0f2963e671970886f001f250fc4f6827cb1f19c3e67143e37b43ca8ee1f320a1f1bb3986ea0fa263bb93319ccc25d8f9088f6352a1391f16cee83e59b8d49ad661f13e6711512343adb9286a4fbe744554484ed827135d3b36b97a75911512349f25c8eccfdb,0x186d50cd2e39cd430a6aa8e7350c308144e2a849b1236708960e66e18232b9248cce2984022f509f1094771ccdc32d71792050f9d5495623b8e66e19ab9017757584504dcf8730859ab0048a9d0c4223be4b42867c67]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 88 1100 [0x645fbd5122448949f60269e512013104bca0eeba85117ee57deafa5f354f04d4be653c8a62fdaa926898897c8a446ab36c5fb3514cd348caca32b32e53209864]) (by decide+kernel)
def stopd6_10:=stops 64 [0x7616286442bd810b61215366735309b6da8b28667091bde2c5109c242f78b14346a7a94a22bc2433aac41bca293c2410296f4550b96da743090223ed0362b78e4bc329e290816d50c0109b38fb89ba3ba860084d9c64454d1dc73370cd5c8040eb3e3a8618360b804460fc2a76e398dc0229b19c2c4738cd12cb8618116513d5,0x54c4dd1216921309026e83223bcd4d4adb6c83a482a481a480c2409ba0c896f4553c56db1fe91fab786da5fc94fd8814e9b56302bc7dd810b61213]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 57 1111 [0x2809991020530130c991046151aca6b77a1fe63fcf8ea94402642540588f7abac5e7e1a96c]) (by decide+kernel)
def stopd6_11:=stops 64 [0x63aba2611740242853e270921a8f626ea15b153604dcd3a10a99f19c45440919f0ea247c22d9e517511848e801093b271391693b80491162713de22d4057940a0425623ba87886773e1d1a342145d1f71375064610a99f39ac1de32e2a69082051373e677845a80af20543dbe109bae71f74df084dd73bbbc64583ef0854cfe7,0xe67a196e86a846791ccf4335d08a0911840f9e644c8cd499f4823e888855b7952d4f614a1c610f9e516c6dd071e459e313ba2d8dba0b3ce3d379758440db9770b71810f8e71114d2003f21ee7c5e163222867b0cd43fbc115d858884a1f8e082de7c6f21e8c661907d11e]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 67 1115 [0x35eb775eb4ba198d9c6cc3919c8cf58fbc1da41b8b04ca650b0f9aa5192d0c60b3d3a96f282c6301316644813cc5cc1308b9e4]) (by decide+kernel)
def stopd6_12:=stops 64 [0x8a15708f4ba30621c1681087c3e14a6aa97472f59fc3ea2201767c3b232922e37430c1b074024ec7d250cb6646f260acf4aa5574375c4441a743045a8ba0123a089d25c8af21bae2220d3a1822d45d0091d0c4f2591527aa5ade4f1d9e9aa90087cba4ce156820a5a8fa14a47a10f9e4031aa3ea2eb3d2b508aba1224067cff5,0x1ce721823964739c86181aa7d590ab1f51433eee2146cf239ce430a087eb25428fa39ce430c147d591ccf431dd0916055b791ccec306aaad8cfb730e36f2399d8608d6c38cbe8e6761824461f16da0cc2ae1127ced4024e980]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 93 1119 [0x253ad3add48298a5c044298ef3e8ae45e563f5423eaa98e20482a212d896f282cb7e754e32dd36c1760d449e2782feaa8a47adb289e5ba6d89d6099b01472c91fef6c]) (by decide+kernel)
def stopd6_13:=stops 64 [0xb0d9061f2d8e45f40fc32478387bb49f20c791a2fa454e840594e03b342491d0c4e23921491f491d211991b47b11563e61eae4246cbb28231cd138bee75308b383481861395446473d3d8e5eb4287d44282ecf8758dd169c6e8618360e8049d8fc4a196cc8cf21bad0644e0e8048e8227897233c86eb4191383a0123a18297a5,0xd2b2e860dd71f3afae8644e3afd9dcc13b55d253705b5d57a39e863ac8bea830bdaaea263fb96d9808b65df4d6d42d87c225c1c116d0225c1c19c004460fc3a1eeabc733]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 231 1122 [0x3fed51190029c2c98bfd6b917fa5441261e4679108322331b3cc6cc106e93f6cc89279b50b65b05fdb57daaa4dac9b517f6d4400bfbecad8f549abaab8f893c13cb75c7edd2fbebecd7f61bdb82b03797ad2804cc80b0dfefaa01314ed87faaa96bf7fbc01342f20b0ebea20fd022b705d87569ebc734f13c17f654549354f0,0x14b35315405d3ce0baa98aa1c50e74b3ffeb77325f3ec419a2798b54dd394e93b4f93cd1cc112e0ba5988c92cf22d5394f13c8bc9633116b22c59]) (by decide+kernel)
def stopd6_14:=stops 64 [0x5fe86241bd1f16dd229a40123439f09d131f469508b965aaea97b3b25518c7d4bc9f9acb0b459ec95b1f9296493b3d4676768ca3947cd2d88c6aba2d6e07f8c71b42b44a3e1fe1996d105da8da19b5b17f18c7d0cd2f8d7b0c1d574375c44e3a74ee1abba6943b839631d6649592461169ba1872d96d10f7b0692c4610c30f9f,0x1c642321569ec71542d07d445a254115002467c3a76e19a81ca628fe4c43211497a1b06343509221f53e1f43537c3496a2ebe7511891813b3e1b0e3aaef46837a6d92488c1f0f8e3a]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 206 1065 [0x5bed6a2c485c241612135b3b5a89058480c2d0241e77890590240e778901847fc5047ec23ee11fb5b04847dd9f893bc13c5cb158b967715408f9ad823e6ed6a21d4f28edb13d2794b627ab664b6088f585f6f51608f396411e3023be37423de1623b6745f26811d308e79db67a65b82f22a12adb2d96c466c2119b654235c96c,0x35a7a3a9b8213e246e164b820112f08cb8ed2a246617ac13c5f475424561623fe0dc489c6f8e245e048bdac585b122b09138a3ea244612130bed2a241e120708f3aa243e4090d909118487c24364]) (by decide+kernel)
def stopd6_15:=stops 64 [0xd07bac9c32de6448ea308202c801ada43e53ba0f761bbf46012763f138588a2a41033451cf876399e860e30d93e5d93947e1917542b50893e399e861270ab3e5d004d29f64dd1e2267c9e4df0d26a8baf9d44c13b35de8e7a3010e7db2d830e4aaea230a3fe821d6d861c945f68d7490048d167c4ea5e4124cd028a423219afb,0x6854187ad575131fdcb6cc045b2ef4506f4cb6898fee1f565b18361f089707045b40897070670011183f0e8e55e1eedac733b0c196cb6399d86c810f96c71ada3f46b23b8648e8700]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 179 1166 [0x504d7f6a82c4c12b82545a8cea03ce536b45545602694f13c04f5e3e653eddbe523e6bd728b5c482b6e6eecc826298098a6dfca115cfbc788589e06e00eb81317c982d3c5304f24c585b2803ce34d530e509554e53161954c193519e432e9e432c9e43a56c580f1b249e4436c580f1839be40530c8642d8c61bcb05606f2c75d,0x190e83a5934c32075943a0b]) (by decide+kernel)
def stopd6_16:=stops 64 [0x162512ced4c57b25557cb44be9a5b118d5745adc0ff08e36c728947c5ad81fe1996df36882ed80c86acb6882ed43c363e41ec3c96ba2fec7c6bd860eaba1bae2271d3a770d5dd34a1dc1cb08eb327ac93b08b55d2875061cb65b443dec1a4b1184330f8d2b2e860dd71f3afae8644e3afd9dccba4a6e0b6baaf46837a30113d9,0x8196cecd6c3351f934871a3e95ac9f843e3ed13497d2b50ab6ba4d2111f4bbc49c2acf8ea898fa34a845cb2d9754c59d92ab1f3596168b3d5336233b3b4651cc3e]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 113 1191 [0x4b7889544bcd6c12f309778425de4ea78426025be058b01d7096d8425ae0c4b4c84bac25ce1625ce489718f6625c616858965842f0babdf5b6a9a12a9e1750c2ea0b130ba896f84b6c203ce12c7096184aec256e25c4b5dec42c4acd912d3149716212cf0b12bf0957b2259601c3212c70b4258612bf212bb0b4255612b70b59,0x6b8b4d]) (by decide+kernel)
def stopd6_17:=stops 64 [0x243128bd45138eee0060fcb21823fa1f0ba0113464685c17b72c960bb24015f983f68bb0608f6aca271ddc00c1f96423c77437ae87e591cb309ba01130d8f5aad961b658625175344c7f700e87c068582f66b6582d9618affd1f8a6e83dc32cfc2468f6191d07b9f44e19238387bb191238202a00623d8f84e286ac86ba10ff3,0xc3967627c0478d2a2ebb0c1b82d6d2273a1fed745fc030112adc3987400c0b2ea263bb823d863b5064d362e8479ce804460fa2a11e4a68831d6ad55138aee0060fa0616d08f3e154022307e197c0011ed07adc17d6ac961bb]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 456 1186 [0xb33bcc5a0079c256eb4d1e6df3e39898b84c3c2109579e6626361313098b8110078c262639662dd66909879025567b9894f9d6620997b9dbd7b10260e4d99b898581303097f804c1c204a5c26064f897f93f94b9a3a66242536373da04a5c9f12fb0097b812fb025ee331f13c632de3fac6313c9c23002fd6e1196fec2738cb7,0x4d7c26b604d5c26a69712bb4a68736d9adf989a584c3c254e1c66269e11600f3842134709519ce6269604d1dc3312ab2011600f1a5ca09a1ad3479899f84cec099984cac263e130f09a184abc266e12ab2129f099f9e66265e10f73759899d81337099384ccc0265e132373cc4cac504c4c264e409919013cdd668131f209712,0x2e0a1603ce1373098f825fd8258e6598b04e2c0b28270e04e2c33cc4e1d2e8a22825861a6609c18079c083ce257e6b989bf84e0c7382026fe403c6412e504ddc26e6136f4a6873136b09bd8136709ad84c3c26ee1144504d1c09b184d5c2556459a04dcc804dbc9095584a8c253e136b39cc4d7c26a67598840f731367009b18,0x2fe13ab61cc48109db84ecd2e91f750017f096f95678b313af096b94b88b0079c4baccc4eac2d003ce12db2bcf1e6274e13a3089712d32dcf2e6273e25ca09659867ab3139b0bf609cb8594162096797e76f04c6c8366609c184ddc2696132b098b8409c984acc271e7198b2de8589bf84d1c26264255e73989c9816271e017,0x5bbd9a018b04608]) (by decide+kernel)
def stopd6_18:=stops 64 [0x899d0ff2ba88c05d9f0e8694745ddcd22c6c2fe614eee274302d743755b91183e1d0c3028ba898aee25365544c5770b6b2abe65131d7eceee8abaf9944c75fb3b8c2aebf6437ae87cbbb86052f8e5984baf36891fddd116d9054898fd80ff18364a2a4a186409eccf804441e7c3ac7a41a5050f8053545f35739a18ec4a1cfdd,0x1c0b140086e87e185ad20ff0bb52226c4f6176c7db107a911e485d9f0e93d90694940bf85da1fdc41eaeb9b94d517d104585d9f07430e59439f1745ad4]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 219 1253 [0x279e2827de17ec13eb0b13eb04660b504505fb04f9c27c604f1c0278e13c309ef84f6c09e1813d7009df84efc504f1c504f0c278e13c3027a613cf09df84f2c277e13c709df804efc278613bf009dd8a2114406eb182c4edc6e276601403ae09baa04eac2c4f13715e7ab31144b73166e1395018b0bc82325d5213e252d88a5b,0x3ef014711335ef1d8a018483740280e05820501c859442c0589f78a0b01611827d6058a0180500c0a0180500c09ff84fec51827ee13ef141602c411827e61609f990b04f5c84f4c279605a0589f384f5c]) (by decide+kernel)
def stopd6_19:=stops 12 [0xa1a7085491b4f7c8d269fca69be52c7d12b1b74eef00222cb3e1d11708f4ba4aa28e9f]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 26 1148 [0x1bf2746b25c6304bbc6500f38062c00c5811201e320]) (by decide+kernel)
def stop_d_6:=((((stopd6_0++stopd6_1)++(stopd6_2++(stopd6_3++stopd6_4)))++((stopd6_5++stopd6_6)++(stopd6_7++(stopd6_8++stopd6_9))))++(((stopd6_10++stopd6_11)++(stopd6_12++(stopd6_13++stopd6_14)))++((stopd6_15++stopd6_16)++(stopd6_17++(stopd6_18++stopd6_19)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 (LA stopl6_3 stopl6_4))) (LA (LA stopl6_5 stopl6_6) (LA stopl6_7 (LA stopl6_8 stopl6_9)))) (LA (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 (LA stopl6_13 stopl6_14))) (LA (LA stopl6_15 stopl6_16) (LA stopl6_17 (LA stopl6_18 stopl6_19)))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 64 [0x3e1e00401467c3040092be92ba92b692b292ae8c8621abeb801a553fda24f5bd1c47f24f389bca2778c297e952851a3f844b073370cd5c22f70041bace15d5dd1bc7f15d58bbcaa9fe54c3f3cb2c8de0028d854a2ba9dc28cff3cb24f5be5447f29e17ca8e30a3efae151851a1fe30a5f5002c6bdde000a3547c3c0017f18ffd,0xe3949d9c23b98a708467750a3502549ee00e277c608bec12fef0004eb1e00ac1467c7d7c0039cf5f0006407ebaf00096c6]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 405 1015 [0x83fb828e5f8ef590f71040e50990b78fb13b6fe7c49c6325c43a81d95f1750aca078ff96c03d21fecc73aaa8b1711288fa28ec9c4425024feb044253e09a7d25c5cf12382cebf7271109045208213b28ba0a884b402c1084f9474d6815ec0f1139f03c197040f1d40881fb9d73fcf4ce1e3a208a429f00fcfa04fd8851f9f590,0x12c0fdbc59c133529fc8245d7a8098a7ad21d9ca2444233e84cf84637d085be5193f78086f04cd374c84ca15029a2729f6355ecc4fdc37e5df9469fbda66e2141f49fbe47794fe43f2e994344fff78f0df26443a39cd13e21c23c3fb8ca6859040fc78cf3215fe5deb3f123c3df220b7f7e50521cc788945ee80f051a]) (by decide+kernel)
def stopd7_1:=stops 64 [0x4bf40051a3fc63235fb391bd0a8bfc6582167ceec8e42064d1fc9057b0b142bbea8cbec434ca3f80589ef1822fb101468588491cd1fc28ca240027e31f3bda4714fe014dd3b8296142a2fe142719bc36d9ff26beb1bb846f7b144829e31f7d6864d150ff2518e1f378219347f2549860715be5466f6d2e4fe39adc00605193d7,0x11848530122a00c92c0461220c000a58c7c055afaf00044b1e001ccfde000cd7c22125fc523a20c14a00156a460a363623d1]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 311 1044 [0x9ae807e7d2043fd8dfc9495ca439f42acc772222296fcff3c43c4e72bec4a041314f2903ae9879474c879ad5ab1140e92609ba1279451d35a442415f4a5d08266523bf61b8823065a289826a12dd3117bc932a0d304d13a4f21ebdf6f41e6d02266e81d87997794fe493c87e47742aa2609e453121e21d3acd683c49764e9f27,0x49db097f3d07fbbbe6df95934e3c774e980a6c337516cdfaf551f9d66c52cfb92795ee0a6078276df9725c5dbf9f46b0c6624e90e927cf33e49a5acce629db650d31711a6118e87867f9e14cdd30f49d4df0a7aa2d807e408e79e78]) (by decide+kernel)
def stopd7_2:=stops 64 [0x6d7d9691ffe0f3a770c340b5588112ceb7ada8fed363de4204753eead363fc81e74ee4fa993f9651ffc05aa6f12d4ee0030db393e8247e4937800416a7d9cf9c7f37b2052c68ee80e28186dbc79cb3770c11fe0900739f3eaa4fe1b268c102acfbeb44ca5fc733f0c1197c72bf241a31f2f8019347f7c0039cf5f00068c293dd,0x4a4081869bd82004bc32d25c49f50fc72af0019a7ba08c187bc005a903e6d69f4dda755718d4187b887905d5a7c7ed3a5f96f1fcb697e5ac7f9c1869bc39c4]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 376 1058 [0x1bee913a46fdcc10cf145728219e00c55887e8cd5b4509c110cb2b46edcc56d086595ab8bf6094d631829269edfb29d5c506901c5f5563f15296c429c218e10bb084f9d042108406e16dd886193e217e74b62176f796d16fd2a9efbc42dc967e08599d885b93e21660f10a30c60808578f7f3d0e45ad25042ac0cf5fcd722d69,0x30436c509eda18c2710d74b560b88be1135571be21b6226a21ae158788699087d597d47ff5508c48d10d34b569046279d0462417042faf714b7d19352faf74890a104bf1ff13bc4fb824512150204503c3114607863bc40b11416ef00c584b14b3e66ac06dfee2b100b08c778460fba1de0ef28830f742b0778ac4bbc77ab846,0x1496537661e51d48c74433c4e8a0b83ec422fca]) (by decide+kernel)
def stopd7_3:=stops 64 [0x2fd0d469fce309064b06260951f03b61929dcc4c4856f97b3fcbc97e5dc7f2ea2fea20d108839521660828cb441a271009a85770bf0fe115dc52a6f50017ec1c612677013151f7a868886afb2e63f8e4fc3096a5f22540ab4fe1c6df4733f0c81af8968447f001c6afa399f864030f97c0289a3f8e67a19035d12d2202010ffd,0x138325779811ffe064aef2fe1a8c7f313789be4064aee3da1fc1050b1e0238c6c49948325862692fa42cc1009808a9400192ddcc4c]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 289 1076 [0x898f1b7cb884647bbd246205608192751216f08c4943443cc243c0c10910f3069587e7348907b3a81e0881d66b10ef0875bd821d62de2902c2339c1053a4e16d366cf09c14ea15b13e6ec5350439c1e0ee7d8ee7d85fb728d43dc37f1d443fdddf276c438c5b10df1e8871b3f10df47fbfb39e5b1d8213e2094408177bb9b7ec,0x21fad2289007868a0bb7a16118ac582507d9ac231087456f45bd16f45043fdac43dc2f586078b0971f6fc75887d83c758690a51f4eae0ef03110f71ac0f5ab112281cff3c8f048f014]) (by decide+kernel)
def stopd7_4:=stops 64 [0x442e7cee1095d1c00d4e8588710927f000895cf8eeb18216c24c0af1215085154de3b69dc4090943edf3163ff81215bda943f8804c0f31215bd4e43f8a54bf476c2fd0d4a9fc12f71db98a8f812110d5f66247f4c4426091fa621a3048be51808b2ef14d10d5f661c3f844b072b70019abba08c187dc0064903eeb30a3f9835f,0x249fc002b07cee1e6a728fef800739ebe000d30fd75e000df547c360bf54c0ab57d0e95ba0043551f3ee44fc222c4388493f800]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 330 1088 [0x10bbfcf8a5ef94fcebad594fe2a2116b4a3bf093cab11914cbe901c5df1e089048f2da0d1c10be18082bb78ad2058466b48b796f08c8f23c23c23c331e09a166de3bd0251061ee50304187b940c10914b7a04ac3dc13045e7c447ca2014f5fbe4e5101262d60021e07587ffab9d6df0f04d6bf66a1e87de5c5cf01cebf737828,0x37e8d61e663ca4acfde220d3f7aa72f3f64ccc2a44c64e6e7911f26e1a5f35333cc7aa6ef29fc812669cacff1a822649ce3fbfcdbf21a798f8f99bfeeab3ef1e97376213e1c3dfe2a8f708f07d3e73d0365186cfe2a2ee94141e928845]) (by decide+kernel)
def stopd7_5:=stops 64 [0x53022667b60c01e180a138adea7ac0db67fc9afac6ee11bdec6053aa6fa12281565fce289526181c56f94a9bdb54a7f16554c53b47708970739b8675738e5276708e0c77314d0020a8fdd5b05fa81055a7b8038ade1152fb0417e8fe58e337829ccee20e3378258cee718495f40506f50531ac1c61267d000825d5273ad838ff,0x1630905caa3e7d588482a51fc62d53751ed4ee316a97ec81ed47f0013ea8f878002fd49ca28b15dcb3042a5df6a63d1fe]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 275 1109 [0x21fad32f2dfef100fd6936028e42098b5a57bede293ac3d65d36028e03c475a613d69cb3ad6911422452b13bf0130d34fbe0a62269213a4d2a9a5be21e3ff6adbc23c67c9a61bd28df715bd938feff36fc8b2263f3f8d459dbf1e9209eb4e43d23ac487c1359ab10eb0e3c104d250053c0a1398f0559b0147213448e472af594,0x359b01472363f35eb488477c527587a5ec51e916f4257f75d61191f2e029e23d1bfdd410520f4d988eb0c10f18f8fd6924f1d9e1b06feb480a38f45ef16b4a59f8845ad209a4eba4f]) (by decide+kernel)
def stopd7_6:=stops 64 [0x2f8e67e19af8408767b08960e57e48332f8e67e19af9218cf6f800739ebe000ceba118485300264d808c244151f047abebc00112c7800733f7800335f088497f148e8830518005f91e9f0d85055afd0017e8ffa9810f33da8600f8c2c10b609057b0b142bbea54bec429da3f8058aee1152fb1017e8feb184826d811322a8ffd,0xd563f910ac5de674ff3363f9992fccb8fe6542fca3215038d824ea9be90197f08960e67e1823]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 361 1122 [0x90136028e18f345ad20851e085dfcb92e2e77f9f14a61ef074132d9f3ccf88131d54982740532f98b880532969ba1fec8fcff3d1fdf5a8f1d42081f12b7873d62606ba9047e7c04483e77f9b7e521cfa366623dc4a812581f9fe7887c4f82a1ac3358628f8f0413ceb0c455eb0c3449d04c7225fd618ac5ff8f04220a3aca28f,0x9d80b402be56c100bf620402e01f91b661eea12669288fef4b9a53a84d9a7d82099ef5f9a5c9d41867ac3c53c7108b5a72028e3d17bc5ad2967e2116b4ba7efbb2dc268b798fd691da109f9e08098b5a44f94678014e05316b4bb043d3ece79ee22d6977123c1da12e6]) (by decide+kernel)
def stopd7_7:=stops 64 [0x9810f9f4c153f2a957c727e195f087f86f904fb293f7800329f780054421f1c0060a8fde0020cf6722c4388491f80042a27c6f295f7800729f6c1d21140145d1c0055297de0020d76722c438848af825ae1d2d5aa3e39978669e11778020db4e26f000877cfb3cd19fe6847f33e17c77412b38e66e19ab845ee0083759c442f7,0xb32735fda439009fb44860117e6055b7d1932fe399f8608d7c2953e8e67a18ee90]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 576 1129 [0xa9a76d204f941f62ca11b627ca0b9937fb1657b94c9505b102e27c96021628ab80af8a006da595f4511d4b1091b885b13e094108c1b7493e08a1b822e0afb10ec9c2339eda08c427c564e205c561fea11f623dd2b0442415f0961514489c156927ed8a588124715cfec1289fb608a3b18c27b68484f88496c3fd059ee2490424,0xfa808e9522cc2dbb14d3ec9db74136626f1085541963a224e26ced84b0411881349f56ca2ba7c1f6297ec4fe6dbb04c3c53f4437fec594ed5b44e8e7fb1657b96c379476080af90ab94629657ce3054b1028dd05b43ec108c37b6525802be3df47bd046214d3b093b604eae6e2112d3e0799779b69f14c3cd3f4a6448a20dd0f,0x1ee23ce89c630ffa885ec409a7604e49db044e02217b10a693e4e069db1d3b79db7b98e87dbce13feaaa9e49199a7f1d653c923314a6ef5789064042d96d02e19296c93edeb0980e189598028e1288429a1109cf6616e204c988a10fe6856c0051c20de023a913a1cc2d84e238]) (by decide+kernel)
def stopd7_8:=stops 64 [0x4c224d789ad010d769ffc11aadf3563f91a9c5be6a41320227349a704c8091dd3fca5ec727e18df19b089ece45826f7fb27319b4fe72246ab7cd286b90c81668d6e3f883a3fdca5fc727e195f7fb087f8598c4f6c07656f6b30fdad476537b59859a3f2f16b14161d94dff93f90166bb9798fe46a3b2b797a8fed5e41664e6fb,0x5ca8fa001543ee5346129f431ea2bb3661f43d58e87eb0566a29a4d8a5d5cd7a8fad19757163c7e6d689ba2173ca89cda590f20847858a9f4b]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 288 1143 [0x39051b42c4095f8bf60609a01ca57ad0086c402c63100bf633fba1045cb762b100bf60b5612d20584607eb4512289f5ba251252595085c4f8626b292cf50245258ed0941740a27042305a1608a325ad62281712b8021eb6e97d6b15c1de03ec96200a71ac13571190b69060ba86315c01433bd765518c1f64beb2a51882325a,0xa2b1251809ab99f62b8b80b809e44805c3203d6970011b0bd9901eb141717b10bd88305c5c5304c230317017c8a609a57ad]) (by decide+kernel)
def stopd7_9:=stops 64 [0xe52fce25f0f563e1fac15904d0fafcde80629c4fe1ca9eb40975766ec34d868d739113728d565fc2258399f8608cbe399f8618abe42a043efad82011062fe409fd7d6bf1fff21af97aa7e9963fb6845df5026d7b443c2f33edf36e05ca5926d43fd42c70f9bc01ee612593f91ba011a0032a1f8f0013fa769a08c2fd2a85f6fd,0x2c799ad43002f710f1b5c841db0c55de7143f2c5bc01cb8629f779c313821fda07aa63e3f37e3f872a7ed0dff018a9fda10ca5d0]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 350 1151 [0xf250130075c4e5cb5c9392e2414f2de249c47695418956085d2101397ddd76f5dbf65bb7ecb76ca37c2d8296899add2894a99ac41f28905ecd65058db894d6210a416b102142fdc122dc4519c42d349a1f70e8130537507420b10927dc4b58202c42136ca829c93102b8252d6256098ac429833c4029e299322b0435ba2c485a,0x2647940e8308c4887fc10c63a51884895bc4575540826003ae09ca31209b5410d05591f2d29b54a6be410d12ac8f96aefad5229057ac5d28b512ac396a2d50a450308cd704c4a56a5bd1542256f00c23324b]) (by decide+kernel)
def stopd7_10:=stops 64 [0x32b872ab700d195c394d7963cd3db7e6878f8fb6287e014fd3bb629e43f101eac7de0843b64e4903f582b2d197c3959bb450aae1caadc4345ae00b8d1dc39597b43ca9e1cacbda2cf105c6f0f878217423e6f0e52de4344af28315271c3f8e66e19ab8460c6ee40315baba37d0c550018d4ee103150df47f9c450c0018a78ff7,0x3d58f87ea800acb43e5f0e54fda2bf39a4106353f872a7ed0625f0e54f5a104ba1ca9bb49c95c394bd0e74ba1ea798fce5a2deb445f0e566ed14]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 433 1163 [0x50441fb041314d000eb91cb792668b542f90413f5420403d642e665fbe2e0bd88007ad9f7c5c39c0cb7a2e2bec52fd88358c0c4d18182e0183ecb791e52de1802689dbc05354ede85c64d1ee65e67f919d933db796cf264739fe4756493f4488120bac624e3120904c4fba08c480a11c86cd52511ee51222da7d8ff94b78928c,0xdfec1594014e1962419e4bc5643576f494084f2a0a0348ccf5f60a0f4837f2080d26c5516f9516f41e92892087d06257b120b794148312284f68116f0f9440b824120bfb04bd6a0b8646de00eb8a210201eb2170138c1285c5407adec2a052c0abd8a5bc6069231002362818461a6a3c17f6226a3f9ca204b787ec5ec4084606,0x9df0c94469ab782600eb811f554466]) (by decide+kernel)
def stopd7_11:=stops 64 [0xf5bed03d54f8ac87ea5f0f547c5655052fb49d14ae1ca9fb41074be1ca5fca57c86cae87ab170fd60acb4507c570c1cac0e5340f562ed87fdab9dcb10f5a387ea800acb43e571c9b868095c3bd370c72ae1caadc0346af004106355dc3955b8068d5e01170c087c3c18d8eaee1cacd5a1d5004273cf9d43072a3e1de1f8e689f,0x201aaf3c693c293be93baafceda3e2daabceca4eba4ea9349d34bef1a07ab1f6cb0fd4bee9b243f58fba2bd0fd6bef05654658fb643]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 502 1180 [0xc90e1c13c82e514ca8849189e75318905c407882a530d0b7e77a8329868212080f41c38c98626df56f82c98680e44820323ca8fb044921ee5f34880f8803b644d06dcd45130d5603b61b9aa4067c5101f590e49a0c076c249868014ec8a4067d1ed4a0a104bf1ff289de27dca07f748462413ee51891218c4885cb710232239c,0xd440042e2ab7a0e1a994433001eb08fa2b1e8021708a66dfec52ca32584b18c96009957d4c890201eb14108c01eb1438aa51890046c5189e7011b14471dfc9c980eb89e68982e01618231232f512010c1a812609e9a553c4d0997a87388340382e8164d4c3239a0410726a6ac8e6248e1dd367808d919488744c5c491c79c029,0xa241710940b884a05c63f8c64f13479a382acc7216f6f98810b8a3fcfd82e24995e54380f5854154085c33cb78042e282a88aaeaa5bc11424edfce0042e428046c25bcf794c4ca20f389f3818b9ce8130ecaa19e009ae756ff79a0d4e4ca31060b9edfe986d]) (by decide+kernel)
def stopd7_12:=stops 64 [0xe0018dede0020afaa1802c3774f52f75bd1ec7e8f22fbc12547b67ed91e5afa86005ef602e57e892a8da0b17ba6f7f79c9fd43001e6eff93ff88b13fa860010bdde08b01727cfa24af137bfbc84fe013377f1613fb68412a90839b787cde4da8fa58f2c78c8254fbb44366aff3d21f964f34df2052d1de79d8ca21eac9e5689f,0x1ed6eeff308c0876126eeff318bdc0106eaf000e67ef00065bf611f50007b53fbc00fd845fd]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 339 1213 [0xdf9490f0f8a61bc47507b9bc053c80521c6301351e839c6fc4477df10d38e837e2f7e9c44e5c053c9d24c5ef81cb799024d3a8721fec48794f7ce728a3f582758c602791d77d99289d149207edfec487f3ee026b3ec57ad1343ee1d026eac82609662e609e62e63ee201742312840439ea22010b82de010b813102c96f106cd4,0x164c93019f6a6193280f24f2b8d6d36f80cf9d33209b26b3efefaa731980cfb22f7e9c216b96f990c9901db087dbe09eb5b2aa980cf8cebf70df9416b914267c81fdd16f9c6fc97a0e7a41324c9c6794e805d2299a602b5885c03e937c3c4c043d2987db1bf9010f644879261fa4c3c47580a1900cf9d0fab79dfe6]) (by decide+kernel)
def stopd7_13:=stops 64 [0xf8c2b045e20e9296f1c97867c93c00c2a2f088316f2076be9c81053c9bff25ff16f1d15b562de17276bf3be909bc6153f1054fef8b263e6f18547e01f3671052fe59409e2b78c2b2d4cc04db703203650e153ee068f9b652f6f000e67ef00066bef00046f6d880d3afd008de86c15fc41d1fee517f1ccdc32d7b08faa003daf7,0x41506537cf5a23da5e8f2f9278928eba378c2b2f1054cade30acbc41583ae7bdf024c7cce88288865]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 350 1242 [0x9cf848e24bc4e6ca3e9c4e5cae0e887944ba8a071fac0d630328c0c118c13930c609c984208c965192c45b1738df8271e77ef421120cf04e2c9ff788ba1129f0e5bb138f27c4e2c1e270e4fa145d0f73780a791c4e1dee221122170f402fd8a5875d41102270624f9d5329ce5388011b09bf8d364c1d602e07c1377640067c8,0x1ec13a727439c39c6304e9dec756303d6118273e18c577443ca071fac0fd94e18274613a3084e8c02746f6217ec412c39d231d139f13800879df60fb16b04e809cd8348480456f77d8810e8272e045181e1942b9a7439cb745063c5cb121d18cb7100b08c4874a0a41f0e3c168c0f871fec0cd7aca09cf80304]) (by decide+kernel)
def stopd7_14:=stops 64 [0x6a18ed54f304406ea18e9743855038323e301eaa861c29f511d37824cd9d1156f6cd9e10acbcba506d1bc73270cd1c23021d849831738020d95e001ccbde000cd3de0008c7800636f7800836d75f8f32ff810a89ef3c8085588113da8de0133670874f010ab7a238fe710926f0008214fb3a228fe5d2791bd1058886f8614faf,0xe3338c5e608827ab22c70f9bc9b4811cea1fc23831dd423831934008dd5b4230633e9e5801a4c7e650ef6]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 568 1258 [0xc908805ff12b794eff36fcab2f883e29a44b884a64c8afd89021052c1215ec18f1652df682b160a12a57f65bed336f4ebd828409abfb10896db88e538b23f58856c420413d16532535c4208c4217ec562ca214896025a0bedca70501e85a0b620a54e096a8f47041356953db28b2ad5c5fb04a6b28cb7da50130136fc130c94,0x9e027acd3173a28ce71df053d68988170591c827ad131101e5f1536fc2754ffa27ac1f664104b6dce71608ffea7ac115b12d35e2538282f9276fc98b106d8b2b2298e45dea97f3ac076c081f7fd3bb5019f0a61182e675e447b437e2403ec04c24c567380890fb0530d31583260a6fa010f17d2b08c6fe4043d9561e4987c005,0x2dc58555520533d6095bdbcce6af1e50d66ae7ba404dd57910f2895ad289575879ac41f560982b05397102803abf60ad697415c452ea464b58cfd9db41ceb188408308c0c411863398cd710251010cc8f17ec54e2b28473562ca21048960914114bf65bed1df1]) (by decide+kernel)
def stopd7_15:=stops 64 [0x67557c0011c0876126370c20c8fcea118308dd401add3ba3ea23797f1ccfc30465f1ccfc30c65f08c184191f3e8441846e8ff3822bb9064dd49b4f237801d1647ceaa1002ee5904956ffc4ea87e4192f5104ea8de002e591f3aa8400bba0c90dd9e43a845de202e591f76b678376a1073a8de11bb9064dd49b5323f80f0c8fe7,0x469b1f4ca39cdc3326d7008fa9040875771e964dd5afd3b853b26ea9962ee39adc0067577f99253208c001ed187c777c0039cd5f000]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 440 1219 [0xfd627f67410c7eb04227ee74be263e40bd8253dd1454c142328f1102912da335fb0508d1e505a8f079d02426b04119ac11416a3c058284c6ca59464b2de20d76f106b64d00c78a058509c2846141f00a0b8503ce8280e141b0a0b9d14035bc502c28260503c280e0502c280e2de280604edd9d67ba570b66b296e2c4ecdaf29,0xd82249109be286e64ea2866489eb84d2dee859ee086edc4715e2fdeda0ddb8857822c6fdb77eb2fca0a28033e48f71125f8a179de28564b7c4f4c268e106b6f896b1019f2465b4ce1fac3f589e79d138f09a181244f2ce89c584cfc02e94278e75d899d812509e19d4f899b805d2277e744e1c2666288344913bb3bee265e049,0xf984e0c8043c9143309f784dfc84dddac4fac26e6010f0a23850fc214470b484dbc5b8b9621ad24582bdd2136716e09467172d2285e13e709b1849142b09f184d7c0b80a218b716287648a1fbdc4f7dac4dac27b6135b09bb922876019f09bb8f7408841144286e48a17921357023890053bd8286648a1581704d4cc9d65b7c7,0xc6212b9b35143709]) (by decide+kernel)
def stopd7_16:=stops 64 [0x8b0e13e37c05f28ee00d2e72edc0bbcfa89f30edc127c47f12b47fbd4bf8e4fc32beff610ffe0313db6995caeea8e3f54517c3ed42775474fd517825f0fb6d14effb823f285729ded704dfa0bb800fb347d9c35c7f2094ee51ac7f9897b7701c1b395ca07de05dc8247f28d47fb12f4fe1deade0063b570ef4fc31cdfe0516bf,0xe4fc31be1c2113d8028b47e5daa11dca358ff312f0e1606b9770181b3bfd897a7f0ef56f0031dab877a7e18e1c297f02402606402]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 273 1298 [0xa9cb04ae5e4a6b9466497719925944240904625ecf704409497ec42024e594967ba0d710e7f4231592d09de118ac1146260aa05f9605f96ac96277a1580272d1c64b3dc17b3287792d22892009cb08c96241e7d8918c420ccb025b14565159462b4bdca32594f728af2e2014f1464b3dc0b3c157b8462bf715c10248c4318914,0x27e25af627e5820ad021b9394967a85612c10ac258268973dca2a6acf728c40992e118]) (by decide+kernel)
def stopd7_17:=stops 64 [0xfbab6c8be9069baa49077afd2047f6d7434d47cb250b1d5f6d5430aea3fa077863a1f15f4ed013b877a6e18ea12b895940d49dc3bd3f0c73c97c3bcbf1018e97cf20818d4ff6a020635323c21c40f3809dc3bd3d0c7208ba1dec9c31cd1c2340061a3ee7804128ee0011a3e67801ae9dc3bd370c7c095ca34a0097a77d41c2fb,0x77b370c73cd5dd7e3cc077b370c75ae20f39e60880a18d2f94ef3f29bcfbaaea8e9baa2957110181f6a968ee1decd431daa9e6088040]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 330 1298 [0x3d8a5aa7389028a0a38c562b07d828ee10c630abd88328c0d24620d297f715a44be50301045185f0c051cd9126b88ff9ee28e61a5acb421b915b622820ac230415ee0685c77c67828de5628cee709c11df051acac518c827146f0a3595b7c3c14670a3195a019f07ca325a17bfb1080135732118852d0462561ee08462b04a4b,0x48c148f086718840830486310a0da325a08c0c1728ef0ed0bea5fdc56912f820c051cc0291612208c5ecf7562418a45bd8928810b8c6205c1062281a08c4319ae028e0e743ec409fef100a38a6bfbc0521c28fe148702906014837b0520c0a418051ec0a3f810a]) (by decide+kernel)
def stopd7_18:=stops 64 [0x40828d50f304605097946a3b844b073270cd1c23021d849831738020d95e001ccdde000cd5de0008c7431bb905ea00f367f88b13b8010d9c21d3c6044fea641c4258100a7ed3b9dd9ce01773c820ff12f4c87708e0cc0d0012f347ccedb295d52589021decdd5251204bba3fb03bd8daec34d62e592c2c76aedaa68018e60fd5,0x45001839a7dbe8043f800439a7d9d96427fd012a6a7f75f8f3374454ee20f367447]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 605 1316 [0x5cb4357ba162044ff3d602096eb88e538b3dc429691885cb574e2b158b4510a44b12d05fae5382078ac5a096269ca232af2017e0524712d3dc1329d586456b87d5a28e94eac0f96ac100fcb0f563188405b35647338cd7014724627f3a4627a04028e29ae73fb17394400d58c80264986413004ca3013320a6510af0c8b254d5,0x67ac38e453d792d17a0fceb05325301430ff87e5c053c675e41121bf12067fb01309335f3820ac11c4a9fd8298699ad0840ac54c5bf8021e12f87abf66ff9010f675879265f561f2884bf7782319ee1f4ff85fe5df9d61e83feeffab097173c48e2318b27b9ac10415e45820a24c4568a0440940cf59ae811172fdc5eb8284a9,0x77fb15b884009ab322d7056222411ee0bd88414b29ae2c10143473d7ee2162d651141f60b29433d6ac3fdc1d64f318f97fdca6b4ae9d5a013d68987f2e5050802fc52d6fc0fc14f5aa64e20fc6fc24f5b264e01cc827ad5303d93e4c2fa2d0043c21f54f587e44225b6e2394e2c0f828d5373d68b6dc45388e079a626836e2e6,0x32ac3ca6558241f042b0]) (by decide+kernel)
def stopd7_19:=stops 64 [0xf5de8143f54f4cbba668a031fd82005bca207d904aeeb820ffc7f3cd477089707393867477f8c23b3bfc631d9c53840d372806cd9c8249de81c0011a0974e6560b7a85ddf9dfdc02de5f29dc0026ce98bb9a0d7480026dd3e677808d663e1b680d76770f334b9c136da774c808ab51f423062ef0008c54f99fb23f00e8734fa7,0xc1197c733f0c3197c23060a6082fd7f5843ccde03e1a3e67fc5fa87e0163338818c6b08e0c28d0009f567b46821f378054]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 515 1344 [0xa02b72b108c4015b95cb0388c96e203a0e015b80e0908421140682b9623188f712b02b74b15ec562318aca4b778afdc6dca81202b75b05de118aca310252ca31a66ae1a89fdd53c873404d22b829a77849cbcaba38ccabfb99571de0b4b534414834243ae9365510062812b70f2dd20ffb10815c1309d37e33c14d592792703f,0x29aeef055fbbbec6deac43a5b68cb60857a9cb4510ef5636e9089588e6c1b5d6e80eba5425440ac3e3a515825103ec34d4b96e5188f7fd889ab9c6157b153570666a515b26ae0997d5826df74c481396cd545328ae1357ccb8f019f4260cfd4125f951e4f098815c4233291b09ab81139021deac6dd273ea511456257128c560,0x8f34cb09d5d26699604eae9734cb02741e996e82055c19d265807c744d9a65820ebd65ab4f9cb568a24d4d4a2bd19cb08c968231e1afb2588a2cf9abf63be5826ac971eac12332d14103e588fb11ee5f966bc424a0a08cd4d5c1]) (by decide+kernel)
def stopd7_20:=stops 64 [0x9f1f806e34ef42688ee41053d28445078a0d0f829e9416029eb13f841c246f0029edddb848136fa504865f1fd12c9d8d9c225c1ce5e19d3f13401d2f3bfacd040873e13350ffc5bc225c1ce5e19d3f13401d3b3bfac9302337809030fccef8007396be000ce9af80023810ec24c761829a046800c206939b681d3f8e3410fbf,0x3e22c2fe00305450bfd3bda4dea1801bbe84f304d979c0060b2f2ff138041827c17f88874106]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 367 1329 [0xbb8b5972c559cae3f22a962fe5d565f51e033e0f9ef80a784819fec156302ab6159392c19e252fec155f02aae159383a550f258eb7dd2aa04ac128df15633a55155f2b0f8f2de221024b91f2dcaa92fb710e554407cb10551cafbf1b7a25ea3d2019f4b00f824ef7e2ab6b78aab9587883eac3f22b421fcbb15534b566532c27,0xac18f77787b846060a1d048b7a282084ec102c5ec108f100bf66b0463128f484212055fc525d7b102af6562ae600bf738c62102a06282afeb756dfc8ac558d9158aafb20abd8bf6e29fe0f28f0d658ab7855dceabc878ab39144ad75a84b4512b9aabec96ad2eff2ac42ab6cab01557655efe2ae6b710a7d83e8156f0ab5905,0x53df5fb3df589078928e9ee8d5ee80c561cef15831463a02b0605ee]) (by decide+kernel)
def stopd7_21:=stops 64 [0x3cd2f0cb4c89f8e9a0fda5e2be9d91fe263a64e11400636f089f11627f7f3bbee001363ea77055a83d21d04d8fa9c015ee1321f803176cee0bf04dd2943e28747f77b985b64e7004b2c9db9c9c210e985a3f00dca9dd812f00e070cf93d0d8a191fcd3d421dc1108b869ed939c032f04422a7069e9fd0b86a0c14a1500c108ff,0x9ca5a43060065e599f944cc6ec197a866efa77db8065e598f15f824cc6e599f82d0cdcaed0]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 287 1378 [0xac940ed773ac0c1de18ba1a0930c3bbca3b9274533e718540268102986699384bb7e022e0424f5a279286f0f6fec0f6e5186c483616ee94371196e5b831188a20c9354d019c60262b80c980c2c319915c0b7c7ba160805a462bfb03004ca31d04ca640588158c74a27631888f04c0fd829846210263a0a7ec0e8a7b9ee0ef1d0,0x518e8c62b798c4016383f75ac46bb4cf7f6200b1c18200b1c19ef902c765047d50295b945101c30e4b8058ec94c946138058e1089704a4bcf704d0a680b1caf3196ee]) (by decide+kernel)
def stopd7_22:=stops 64 [0xc631d9c53841d94b3409e363f676f7914a80375b67663048fdb666cc114e85770f304d8f99e88d10bd1f883b253065e20e92904ad3513f0ce187b3092f3bd6226b2708c18cbc52801065a190fbe9c03065e1106212da05ba7f44287c01665f391fb06163ccbfe22c47e2183001821e32f0eb47b7904fdf4e019b965387850fbf,0x78ecf20a363e77a254c8fce0d1bc225c1ce4e1813a3c86677f8c23b3bf]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 554 1401 [0xd24c3c8ea1b0937416b29913a01a2fd1440ef58c40b9447bc265732820818e884085d14a619462968301334d3a8368772807dc5fb1d14c0c58837ecd631881967b8466484ca663a85e8c4c33588328d665d0130dde9149ac83261fb88a2094c1041930fdc6fc045c675e49f20163837a5ee0992602c406191c8853b9d794e868,0x9aca210427afd891aca427ecd60690810e83bd091ac631d2f993fb1d31987f2e523e0814c344d04bb7e022e05c24f5aa7941bca284c3a34f532f98663342dfcaaa3a6999f4390cc4dd08c4c98704d5a65b30cbe73755dc99f1794992cc3ceb26caba03b648c74b6622728c74be6138c63a20c8df80b88a301314c0c42f66b165,0xc399eb00d0773f41204187b8185431818665da30aea8ae91877328ae80130d01fcca228853419db8fad55f2182620cd204f5a439db90fd4aeaabe75a1ce3dbea94422cc09d5c6311e615d5574999ad2e6844104a2fa8863128beb6c6301315cc8061a9733d44fee1d26681349eafcc0f2093341fb802671]) (by decide+kernel)
def stopd7_23:=stops 64 [0x8dedb101735fa011c53fbc00399fbc00196f854a8ea0029ca7f7801fb08bfbc0031bdba20bf400cfb3b8de84bb7dfc9ffc4f08713f8004bdde020a90973e7dd54529fd99497f663138e9a08142d313401d3b38456f9031a012959d8366de20a944e111fc63063e1660229e2c6424de2243008e0c28e04fa400b3b3ce28d8ff7,0xc2170f9f4220c3cd4fff8bed1f8241f47c222b588054569dde001ccfde000cd7de00]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 359 1403 [0x166b204473c5ca24166f0b358166724598c244413a41181f8f018f561ad582108f014918c165b0e8a5d230fe65bcba0ceddbe21cc595dac58cc192e8b3b748067c8f316530b2b9dc862cae331e02fd9910b5e53ab5e507916573a64107935bbc57c9eac6245037786423102cbe0dbe675862033ecc78902cbed6bd99072232ec,0x2ad2962ba748884fec40b459dfbc4a2504e0bde2d0e4f88b944a7c3cbe2b6ec5a2c9f1687078b4193ea04473c5c5a0dee8a25d80a780f0413a4118ef8da512859fc2ceef7a413833fde014e28942cf61673217166724ae5c053c907d2166307bd752fdb1be2cfe7aea2cf64878b3783e90f4ac175596f3bf16775bc59cc90f8f,0xbdc59ac318adbeefb102b100cf9d052c5ecb7ab1045cb8f16]) (by decide+kernel)
def stopd7_24:=stops 64 [0xe821f8dc733f0ccbe01d0c3e5bd620df4a3cbfc408c001f96142a3fd4c08799efe2867711d98fd6085b0482bd858a19df52840467b886fd6309560b93e7d588495451fc004fb139451633b96608b4cde1da718fc10b2b3b9c61263f000a21f4dcb3042efac12edf5bb4e2147511c4bf8e67e18232f8e67e1862af90b810ffd,0x1c0089e808bfbc10206cfd627f48099f9c4249fc0021873e3b91fabfecddecf42c51f80eca6e19aafeb071b7da2f4a2d2fe399f8665f]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 239 1435 [0xa3c6de5eb80821385b88eca310216f7f34025bb7ca37c0d833fbc3d36e5bb7d632ddbf833494b748403b6296e3196e0aeff0e692ddbe1189b708c0ff6094efc631036e80aadc5a3c2d1e0972c230051c28d775a42305002b6f622dc15cb01f622da047d1576e00c183d2ac0f560b45b2505a1d928ad3bcfb15a4fe7d82d06c94,0x5d08a096f51e0b4dade2e2d2e03f9f121e1b013d177de7b2c05a4c23d4cb08c01470b8875a2d8b49]) (by decide+kernel)
def stopd7_25:=stops 64 [0x7f0f3a48df904054f5233f0e309d6fb472946e5fc733f0ccbe012043f178e67e1997c024187d2f2013a10f9f4723f0091579df8443f804808f94e13a58e1f37ba1ccbc22800c2393edf46a1fc0022393ececce3f87796e90ed76f70be00c6573826f54a3314623fb7995e91bc50f000e4853e7ee0051f4fee872bf009061cfaf,0x95a1b984f9771ccdc3357087cc168207ceac1002ee59042f63e68352832a83e287129664fe576716fa3b1fc6a50bad3b9c307982a47d9cbac]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 480 1444 [0x8c6205ecd785bcf8031e6fc6310268bf2dc9c102979794db7507c3d231020802c716ec9a409460260a62b27165587995620f8462b9728c9710026ae65592e5d2325d1c64b944016386325ed94405f8ba40b18c402c6305c05d0028e137809acf8997408213b2994f8b87e7c77c49c76028e17ca49cb5bf011714ce7f204e3b,0x1198eac3f5e3822e5878aca243f5a04d3b976bf3f87d2b10bd2078ad0ba09bbb724fe6b03481ab7410abe9afcfe512b10f580b744296841657ca006d82beae9039fc036c915f9620fdca80e7f104a80353f944064fe233e51d42368d9b49b61ee8a6233e225edc1375be2167ed88e92619fb6825edd5a225fba03b633f6c41b1,0x1448b484402165ac1202be115888609a4dd2b110c534a7d0189f4890649a5de021603a735d015714e20ff0d28ed26e6508c828e844569f37228e2293fdd82]) (by decide+kernel)
def stopd7_26:=stops 64 [0xb54be802050f8ea399f865bfa08163e7d9c513ba44873a7f28b13b8f9a0d4a0caa0f8a1c4a5993d821e540284e2bb86db37e5a1ab9868f70414ecea48d4b41c3e07cd06a5065507c51bed1be502851e0238c248da9307cd5986a58d865583e2c6fb5026f956617540b9d865ba140a8f50d825f328652c39f05a0fbb8f2830d7f,0x1949c46f1c515b8009f40285bb8e67e196fe860a000850f9dc2250727e18df2d52ffa0230]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 412 1457 [0x82629eb579fc9334c380d98427fe44834afe438460807282060216109fc3fd09a3b49a6c9806d8429120d53fd7d24fe19b991799457d27c0dc8927fa01b30899fc0d114c44c0ebf3fa6be18873fd2121873f88dca0609f97ee7d81d26875f01104c532821e43ca0301f6026499410721c7fc4442212021e18c485d88588484b0,0x561eb0c0b4c3180cd65ae08043c1e09ab0f287d172c567a08b9692b0c1359d70050cac3e06535c5a281f03408a00a181587ac3e02609015f64304c483219a4dc520c8e694f9ba14d09f96830769120c966977870c03010b093fc2602be03404c5344e1344dd806d839a6e9eb571085d9a6241a4fee987053afa0351cdc133fc3,0x216a9ad5c09fc054605af2912416b04fdca442497109109122448480506561eb]) (by decide+kernel)
def stopd7_27:=stops 64 [0x1ab57738a014999cb1c60452287cde710927f000847cf9dce10409cb6f0f9048fe90ad1666f38af14973821654ee3c67114877f80450f9ccce5029cbe805cf40b1c3e6f4d74ff406ad7e82a414fe70b7802af6cecd68fc02e724b78dbe8fd3b89eb34823e1f5534fc4f4e25f089fcb1c6de6c2bfaa9a7a27a12eaeb812e656fd,0x4312cee1da714229151bc40d63290d02069ee004243f33857965040215b3e772c716f2051fc5e505dcf705093da84006c28388493b88041d67ce720f738848bf82]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 418 1491 [0x917e8098c64b17b14b0b6097fadb91d5581a8b2015ba5a55827915889104ac8caa12c10529f6a096a8f2700adcad29f6b6c1201300e08a99f61392f18f3607aab86b0d24502632f114420075c02f189e9aa89561cba6aa8522818466be44ab0e5e835112b78061196d2976ca0a174208227e6fd5406aca5b9bf552b894571211,0xe8a15ebbeaf40b8c51210dca21d12b000db2561faf86e24f8895878e19fab85f107900db0c62bd66b827e588835895f4510a44b104142127d04b100b56505022032be24118963013165b096228e2117c050c8e7121f0d3ea7d04d6fe201470ec40e75eed22b016bd18c0d2103120286f4036c15f57f40e7f035f057d3e8073f8,0x2f53c4830057c36e520853ab8a5]) (by decide+kernel)
def stopd7_28:=stops 64 [0xe08deca04bfec60539fd2578e1f378228147f2549860715be55e6f6dfa4fe39cdc33ab9c729373de08ee62126ee29a0441bd401c4efbc117d821094fe4ba779c4249fc0023c13e77388493f80044827cee588814e26f0548e9dce27f00099dcb1c6de493f829c1ce7c7722f388ef2c79b8d43007e047c6ea1001b1a7710476ff,0x9526181c56f946f639cdc33abbf4e91c0ed73738e5276708ee629c2111bd41066a7b80389df1022fb04cda8fe142715bc36d9ff26beb17bd]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 234 1498 [0x289caa62204fde5429849bb329fc92796f8260eaf7dbd37cda320279dffd89cefe9d6318b5bb04d202c64f87e49effee5d829b780adbde5c13d69ca0414d7c404ec92b04d5ba2affadf87f9394ceffefb12c61b8e826ae62aa463aad2b27f156919910c657c15865033d0dd2042289f570111084af8623748413eae2b43a0276,0xca01573b0ddbfcae7320a689ca3b2dc04ec2bd0c13d79e8394eb0597602f6273bf417e3b4eb7609a]) (by decide+kernel)
def stopd7_29:=stops 64 [0x75004469dc7524a1f86eb1131f0bb66e6be11660c08c1f2e91da37a404d4ee8e24005c559c73370c0941f2b8016547750dcc515819ac0e35020ab6f61dabf9c4a43bc2377187cc1285ea41fa44615547f0417a9ddd11da81228b0918622c0ed67e142715bc36d9ff26be919fac6ee11bdec6053c46fa19a5fc3b4df928870fef,0x482eaff118ceaf9d94355a00122eea3053398489bb849b4012023f65908189ea0955dd9488d40ab68011eac0880a3e]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 428 1513 [0x535c7651589f1f6204135653ab94010f01ab401e900f4a7a42ed09e1405593abb35568be49950cbe1ab11976001b600ebf6ca2b1084829616c6314b424a6b885880fd6535d2574eaebd0036c0698267a3aec13b934c004ec2bc80a385ef4027e074a8230051c009d810ebb3de02f6143adf10147089b75d8fbc0051c5bef3d1d,0x8a2aaefede86d55e3e3c4a315da32dc4a017f7b41e52ef18cc886555c4227bdbd2b5286a0983ec966f4b3e597a9bd2cf1eeed65c2154746dbc8f42eaae23ded88556f4a54a0ab2750425a4fb16b822d748a27e40440b480130075c29e40fc484e9e0b124e498895d2296f22650816906401e34465bbc65ba0b705fb259462782,0x938baa28850200bd815794db9c554a5a926af1e02f64ac3123729b784db53204e4bf231ea6baa1d55712de6fbdbc23cf6]) (by decide+kernel)
def stopd7_30:=stops 64 [0x6c6448e080b33a4093727c8a042029eeec012020ed4e271c9b86908ae1da71431162acb0ce58e06a00e02c5238948137fa40291c3e673891770937123b18a2b819ae071b8156ee6126e2404dce003b592022028aa001c6aeefb31cdcc32a9849b89013b1941a40073ddcc73370c75c10c087ce650641cf3770936802404293e5,0xfcba275755b74713b702edcdce0fabab845baa8f7b6bbfaa18c395c739386093747705618db338e7270c91d1c3dd847]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 543 1523 [0x44a3717f70377815630164db8c0f8606c302e18132b8c01ada7fd86faeafec4aca30dedc180f0301628ec58befa5a4601c30068f05ffc9e9588229e18bf3926eca56dbb17fb1b8bfb85fcc958822039e0c5f8c905fbc2fd6656b6d3e849bf99435370dddb05f9c84f8bf18a3b42fb6ccb05ab6523c067c918c275738c2728adc,0x3b98802b72b9462b9c624f056307639c42fa579c54328c57451292ea1181ab35c45587e7155710849d51debaba42564b55b718373b76306e76ccd5be9760c198e4d3dd80c1993c0dc112834fdecd7b1097c48903b4b39a9dbabae92444dc17ff27bb0356301e4edd5b75718075b760b5fd96e6f6c60bc30564f18270c118a20c,0xce1027b218635b0617c03c6185b0c2b8614c818135b4204f60613c9184b0c2392310029605778c57431894795b758c2757f60c219632dde313c9c610c0307ef65a6118ae5c4589a7a521d427056278c6204480b1c5bac66bbb15ea4510edc1bf183f16a060ccadd802962778cb71284945a99ac9f6a8a2d7b748cb728c5708c,0x8f0c59862bc00eb8622c310e18770c378614c09e6e0304618ab0c53861cc918801cf02ba05fdc30d64f8c5193e313e4f0073c183136b69e312e404ee42fe6b6312618670c4793e0476176e3116027b219e257181f217ef0814d801e35b188720606c31064f27403c6430fe187b0c3b861cc30de029b208c678c0b90bf5861ac3,0x57e18bb218b727a28c4304e05fec314618]) (by decide+kernel)
def stopd7_31:=stops 64 [0xa7bc95d08824123b0f9f436d3de4ae844120ab6fa10ff0a7d88fa6a2c11563e61e6e40848cfaeb949de26a3f826715f69347f0ed2fc33d7f1d3389bcda481383a7f604768555388de08d9d7dca388df9143292cbb86db37e4b5c1053b3a92a4a0f99ce2122165d48eeff394a18ee6cae4e19ad0e28969b8d29eb800c08375397,0x53d40db21a8b1f3e22ac13b6be61ea7eef21236be2025fc515819ac0e35120ab6f6f7e1b6bff237c22c4ee28a44838d3f86d]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 464 1566 [0x7118c42448101caead04622966835c0407065fd7ec239a25c568325c231255a016ac25eb11202ae7444ec232dc58ac3122cf7d8830128ae3b28ae27ca2b9ee917e51a8695872c552225a18d33976a903a7f60b4ebb443567fa4620052c0ae0883376ee1663186414cf203ae0fd0c5fad9ba19e0eb94cd1ba3e6dc02bf003ae4f,0x37b0927d95055bdac075d68051c9d83bef36028e041e0ef39384e20c46fdbd54243c9796ff7a4eb0f6faa85d066b9510d84608465b36028e10f6fabad3ecb62b86a2503c36dcb86b2c1beadb116ba4513c01cb00881684437e00eb8631c225748a5b18c723a024f2102d088024f003c628db3507349b7040737f520aaac62b5,0x3f39f1d031aef7db9414039605a7a1903031fe4f431a601cb02f60c7d858c718114f37063dded031e64f8cfb711c02af20633c049e05db19e238c7d863dc2bc632c31e600abc0c77ad8b01e30c758639ccf0638caff78b47b6055ed6918df0c6d8149d28ec3f5a527878754013f27527bd3ca3b18d70c6990628633c319612]) (by decide+kernel)
def stopd7_32:=stops 64 [0x5941015fc74cbc3bd57c3f8074b9fc073a7f48b41954ee272cb4c01e0a1f6748b1fc4e56f1b13dfc664f6432113ff870d4df4ae991ff870b4de37e846beaae8bf4aa414350235d6ee4769fc625833209bbbc041daaff22080a384a529a1e7afe812bbd28afe8a2826a716fa4f17c2c484836c334f8fcd4504551f30f2e4246dd,0x73a46a3fbb07c946b7b427298f80f9e66361a960cab07c4a304e52d664771ccdc33572051ba87ca647f6878d6f70f1fc78f327ba]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 340 1601 [0xe7f4285cfe510220b705cb18c42d586e2d5cf45ab0dc5ab94485d8bb620a129ac057dec42c057c8f7496a553597ec161181ab4db2836f57f41061ee525897783a23dc15d38913ae53d48212435ab28877d9ad5a043a030656e9414ac39e2a935ab295f327da9af5ef8ab462b570051c0b5fd89fef01470bde3b0402664a01278,0x3d88d6498efdd6699add806d8a2961aebfac1344c2bfead67f8b58a6a984fe02164002be3472b27f94d6ecdf264409f351feec388d648d448ac40b24aa2456ef112c93a89281a4283409f420409f288120010f2bab0f35a4e810181277d822e5fa2]) (by decide+kernel)
def stopd7_33:=stops 64 [0x287c6f6827d09cddcf4581f21147e7a2d5a0f972f19756f9c51b9ed0456f0f953f0059b9ed4e6770f978a7f20a2802d377089fcb3045a11f3edf4ba3fa47b046f3674cc7fb1e51ff293283e77a5b1c87e1bac44c7f735f08b5063098f97523c3bc024747d271456066b038d8156998ff661a113f907eb888fe17a80810898ff7,0x1fbf2252f9ff6897537bdf87c97f48119bcf458faf0f9516c4ab44e865d93956839cb1f6f1971fcb1df6a4277085fed2b0963e37800f9]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 321 1515 [0x8ca58654c0329e4329674651c864fc02e8ca3b587c650c3b193f00c9db58326e0fd19376b41f8f85f16fe47e3e2b006cd2fecb7158b0f481eac75c41d89019331ae6e08c97844580eb93c9c64ac515c64bc325610820649c908b01e33465bb4620052c9e32460f4cb16ad2ec41192c49eea582b3dc4a4538eb94428450303ceb,0x3b15ec4185f763a09da1d065bc32d60e8da8037e1740f59ef49e51dbb1967047c52013b0226e3aed3bd7cdd51d195b1addc7c10ca59d417c658c0286195f57cbe32ae7404ec32b60f76e8cab8be81d110442be028628054e35e23704fab87a659410f2fa04ec651c02c115c0d663286168ce691d862193f06b580ca38432a62f,0x4a3e0cb981967]) (by decide+kernel)
def stopd7_34:=stops 64 [0x5949c517b8738443f963cdc603f29b8cc945ee214951fd22c514230d2081ac63b801090fcce59630227305e51dc735b800cf0fd5dd0bbabb8a680107751ccfc32df7841bec24f62179c847550d8ca28118480377589fc004fa938c23e5161f1dd23270859aa008629dc4530a6f902169dc32d02c48196a0f96fc2c4ffb4922ef,0x101fa13f1181092890009fbc7c1e9a3b8e7370ceae29c2059bd400bcb013eddc733f0cd7c81657d49362b19454e2793943ca]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 339 1626 [0x6b0f19870ffdbc3c3d6330e0f5a487ad5a487ad5a48650660c63cb0d580818b45f35af6d94480ff0fc7c4a6fc212a2763ec015747f5a76df81fa065fdadd938cbd8014b0cbf865dc9e11832f604032eed620a0164ff6806d8a0a15ab8914768051c210ef9fdcebc006fceb7e20927a01bf01991276fd1d3d0242f23e189e251d,0x3e4e3fe5bd6333e358ccd89dabac3e6b199700276199f57c666dac3e332e7fc3fed322aa2904eeb562904eeb562904ea291abfe44d5225291a8021ed4d2984c3c89a8460b29bfeb286e02c42bfa0250664c3b7758cc9bd1d8b132c5946265eb4f747d43befa1ac43ce22be1f0663c1eb198b066b108dc563fe1eec663c9f198b,0x462524668c0cd192092]) (by decide+kernel)
def stopd7_35:=stops 64 [0x9cddf000675724318e6112e0e7350cdaa0023810ec6e1829dd4a459b8abb5722528ca6717708970739a866d50011c0876370c28e5329057508963edc73770cd5c24d8917380a6363c0011849031bb8a50020aea142ddc2258399b866ae117b84f9067508960e67e18232f8e67e18632f8460c2050f9f42250727e18df09f08ff,0x4810fcce399b860876572d766e38ad5c7a5ba86db37e4cae492373800a76757c003]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 457 1489 [0xd96c66ec0908b01672016708cdb81172c0059c219b30859443386045820b7e07e08059c337e19af22723e338619bf05535759fecf58cdd866dd54d466cc1e919ab0cd38066bc7a098b97ea41302719ab022e58808cd381172d07f2021652d2017e1dad6913e85a7d49eea5a52449049049424824824a08c4cb8c62423121e090,0xf8ce78671c9f6252dd8bb6ef54efc116c1602b67faa89c0674c8e2c4b60074e019cf04e2cb63d558f19ab240403a70b23c5f6dac176f4f7e33a6b78ce78f74823dca6b116c47b80b116fdd22ca0942fc05825b097019cb00b04b60338e01622d9ee334e48277fb3dc5f3dad6b17789f72fc672cef19c711e945b3dce782e50ab,0x11f432fe19bf2b05833de1d8bf3b588589f17e36b288af94d6096c457c0588b622be02c12d88a3b29ac12d884f80b116d37e0cf59d93ad60cd7847b80b04b6233ced602c646e93719d77a33a619cb251b8cf185833be19db24dc675d9]) (by decide+kernel)
def stopd7_36:=stops 64 [0x81f36a8400b78fba09ba0c8a0a9a2c40af849fd22d7778007337780033577800237778008375589dc0080eb3e672eb5de9b537a6b55f52057977112141f33844589fc0081ab3e6f7134799050d5dc45dab8eab771ad28dd69a49dc51da1cedc2c59dc225c1ce06eb889c5c22da0c61d5722bb844b839cdc31eb80085024d3e7,0x52778a114de81698482c61278a6c1730943a160d8b6fd4dac732f0cd3c236b14610f]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 524 1648 [0xa115d7c12105081cfe090006d8a7aae92311ac4a0d0ec489299883701622dbb488f701622d8b27041d802c6d70336fd06b01630cf389c4df8875bb1480dc058ac03ff60ceb82588b61b80b04b7009fc33ee019e31419f302ca20075c01d3840cef80a0c02c45b067cdec19db200e9c02ca20078cecf49348ecd34827d134990c,0x198634264cfeffad63a5f35a12340e1a0f0d05b5931534681c4fe2b41ba07ad2080ff76d9fca2d621ab0042c840057d2cff437e21f621a032776eb27288b6021514433fe49f35822d9acdd02b0f28ec680c9f19ff6b0f19fb7a848897173c48e2510cfd97bb3eb045b1600ab84504a2097ec4ec045882840e7f048488120b820,0x690c2e9ec78348e0690c240d1f816ba80d1b868bdee868ec3ea741a3703466105f4345e49d575f11ac1a2b3a6e851ac1a273a9f289f74a0d119db782358343e75de80d0b38343648d078036c54257d7b89476e9b83456420689c028d69f1a2308687c2cfce2ed7dd8d0b8682c3a5f568684c24686c342e2]) (by decide+kernel)
def stopd7_37:=stops 64 [0x14285dd078114405dd3e8fba09ba0c8a0a9a2c40af848f6f160859f032e9bc36d97f278d3c814b7ec5080a766d2460af78b0f81f74137419141534353452b445543c54782163042d0923a0af60fbb04dd8322c15361a9b14ad88aaa1078ac6c13709445950833349e2c64223346f21365e346d3d4a588aef18cea210f0de4fef,0x5ca07a7d3a1589ddc5cbf10e2a8be216dbc733f0c77de04507cde393f0c6f8bb97f781]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 444 1681 [0xf700e09a32078f1007b78824f21c0fee844e13010b3a2897b3cfe7fbb3fb2749806d9209fcafa6711dba6e675e6507f89fc92fc8ceed7cd374c01b30e884bd9c5354cff9fdd3fc383b743cfe503bbe873fc13109e8540fa6a610cd405324e3f287d1d483809926c98a67a6999fa26a9820c867d8ea321975de901cca5efb1d59,0x61af5728a215c11d66b86fb557d618262d64a22582218c60b5749ff419442e586adff04cd3325323b5f2867374dd20359ba9f0412627d8e665dba50d66edbfd86f375de80e20449fd93af80882629926c9926ec38a6a9c27e980859d8a67fa0467f54c14cff412f673704ebe1c1314dd3e4d126698701b3095fccfe8113ff207,0x1496240b4ac415c23034318834af96611334ba11734ba24a561873562e94c59ab4e944ad07a0f4ba8504607ab4e948d9a5d0c79ab4e896fe85cb104f58]) (by decide+kernel)
def stopd7_38:=stops 64 [0x2415ec2c50cefa93ec4246af00b15dc444087c7bbcb042cf9de9cc84140a3f920af61628577d5797d8871947f00b13def045f6204253f8b7aee482bf8adac44e0af4ee1ce7fac27e23f303e2f21f588f815e9dd595029c26d3ea2c9eeb13f09b2f484d623fd38b143c431f5897c433ba868c26d5d7171fb8a8be172117f40f7d,0x3758898f845a83184dd10202dbd59d019e9ee2123a3f273d5408ec9ee0122c3e338a2b033581c6a10156dec40d7f0af089dc83f5c6c7f1017a8de918206afd6085b3b881abf]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 290 1733 [0xe8916862e59e8a6e80b3b5826028e23fef3d1dca013b0098fbad65d9ae09eba40e9d1514c777f0e6b56318ac1374ca40e8b402ae29ac17bc4745a25fb034e8021e18c010b06228cd67a848b173f88244b18c1b62edaecc0c582504358839c2728c16217b05826930cc0c402fd9928cc8b02711496150e28841182080d7b12968,0x5867d82c53321192cc8460b14bb7f710e9c62ba68c04c968a2142c4f59121214ccd6b6e205651dba205fd61efe947dd800878318c1b7ece7cb10]) (by decide+kernel)
def stopd7_39:=stops 64 [0x97dc94be391a7723156b4fa6d6421c8507ae9fcb64c2033dc7cfb7b8e8bee840d8919f91f9847649b3e6f1895dc4050d9d7f4fb5be9dd7f74932c4971036eead2bf916aee92ab11fc2c436d8fcd45822ac7cc3cdc840919f2e925695fdc0af7b91687f1019ec3d5408eca0f8555588ee20f3d7dea589de9d4828ec0b11c20fbf,0x2dd1f802ccbe721d1a1d297ffa123b9c7b90fc24f6312bb880afeabe9dc0246ce2b6bb873afe49677fc849ec74422fee523f72717dca53f7273c]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 328 1727 [0x4ec24a3b8f80ba2f5df5d1b3324f01745fb25abb7120ca6b4846062c259ac105a15eb49775a10c116d19ad5fd9f6545f38035e1df7d00b103ec1636860085f0464b06d0c1182c05277d881b2f08d9385d3e0a88e54273d2e54a82ab19ad5c6305abebf6640c967a216203f59414a5c7c059ac30c4ebafd8b5c4085f389e3befa,0x20451d94421d43b411883100b4084fe8a203d6846e069f08c16afacbe2b2801b697ea2dd1aca0b9ffd86eac1288230dedc04a2baf8c6478b97ec42c2303d61e997ec5ec40a0c4055ec41fb2df2fdddf2e3c5a1f74ac4740]) (by decide+kernel)
def stopd7_40:=stops 64 [0xfca15423b9e79e60cba7b607977ea19747f0b11c78f8d3978e43f0dd62263e116a0c61374f080b6f72d47748e8f1f53802854771456066b038d8156798ff640a113f907eb958fe17a808108c0adaa70739e3e03eec13760c8a8b0a9b056d272073a117c246f1ccbc334f14c20599b400739e3e6f949a93f0c8f844fc517e20bd,0x657c22fe2885e4827d3d92cb7d3d8be19e9d977a793fe70b7a774932fee822f79c1228563089fd222b6a622]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 370 1671 [0x43a3189140d228908dfd82036b6d631836b628c96876eebeb0c6d5d83d5d57ad2475d88e32588d7ee91c64b11afdc7500b0d0bc56a42114b0d583b1b530da580ff2be369e1b4704fe006d8104bd9c6d4c369eafbb4217389f28ce35f7636961b474462531890645d358653becca74d6ef0c8ba1ad0c63bce019bfb07587384e2,0x9266add10ac2fba081f56e892e6add406e3a6b40943189e840ef87db13fd89e91448789b7ec11d1b5b6bfa8a206dd0206dd00cb04af580a1b585fafa4add39c44feaaa846316b888738027e01035d554a325a08c4f402c06dac6e11836c61b67216510810b01b63046210201b5f0b0f7d14b7]) (by decide+kernel)
def stopd7_41:=stops 64 [0x7c3351e001ccfde000cd7c917f0021219a7c3f08c25794f000a1093e01184af29e0020df5e00882127cfea045f3d31094fee873370cd5c237720bd40084b0f4c5bd3b8849fe7b24bab7d3f8be93a9fc012f8849f3b842415fe9f45f6c58b65778678eaa7f23f4de399f8608cbe399f8618cbe11830530118308163e7d1c2f2bf,0xe832df7d78048cfde0014a78007e481f3eab7a4fa37731488bdd058804af066b3f67b2fe399f8608cbe395f920d78f9]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 338 1639 [0xe45d46c7c4e84eb7e4e9d884f5cf4dff728df270404475be37c9c6a4e0909b13d00a390177a3fd8205de4f00bbdcf44ee9465fedf938eca3b127f621f621b6f6b764e222da049fd6088b636def520b113dc9c445b35a0dd11f2712dbb1d3710e82df9ef8ec76b182ec7d3be3a2d74e89d4ad3a95a753a958ba22744eacab7514,0x84841b9b82973b7e370639c231d93b7e804edaf1d27042423bf272802f627100a1d4217e5fa17449cf52c67a028e2ff1b7f1afef47014721b773bbfc6dcdef1b7b0dbb9d1d4f1b7b0dbb9d1b6f213d09e028e1f6ffd7ef439f81258a0db9876036e622aa85af1bfd3c6fc767be318204964f0092c093fb1db7]) (by decide+kernel)
def stopd7_42:=stops 64 [0xccfc3040adf0817a8fe399f860815be30ff0bd40450408c207c7d08a0030db4f9bc727e195f08bd9025b47d1ccdc305bb571b742eb2eeff308dddfe631bb8a50020dd4727e182dd5f1b71fdfec22fe30fb0b7208fafaf001eec2460a2b0733f0ccbe012043f178e67e1937c900487e2f08c2429808c244221f3ebc00387e4fbf,0x22da0dba167a1c7ade1128392f0ca78420bd20408c087cde402f56d2cf1fc727e182f52f8dba387a7f1]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 387 1738 [0x896fe1add431b8b037260c6e2c5f48059c90dc595e6f50c6e3c37160f5846062f624065411882adfc010f1ad5ca080878be01e1a417c0f0c0304d613fa0139ce2a938dc18a4b8f38027642edd97fbb297ffb0e5abbd799401471efbd5a0ea59f84637e0dc3b289c13bd6118217e31805de101472efcd846208c423b6fcf50bdf,0xe5c188dcb90bed0050c6b574319ac39712c66b574b19ad5d168021e105ac3e1e8b45e201432d61e1f4b19ad5cd715818b412d14568268cd6ae5108268cd6ae0797ddd61eb00c030c1ffd61f0f00c030c0bfac3c3e81338268cd6ae018061e1f12f627c35624d18ae9230305c4b7f01b8f6b350403258900b3850837264b68aab,0x4280f8b121b9b6b11b9b217da00878d6ae6b818b3452c6]) (by decide+kernel)
def stopd7_43:=stops 64 [0xccfc310087d7ca8413387f1ccfc30c6be1aa81229f4733d0cd7423060a60355400245be9eda7a382ae901a25190470819aa7d4a14ff008043e771c9f8657c22f6284453e9e397e00d552f8e4fc32beff6117f187d8528a4fa8b6836e859e871ebb8e4dc305ea570059e80bd2000836e7c05ea020423000bac61f3b8a42017af5,0x1aaaae9220c001110ab3e3e8e67a19aebfe422fd0a518af211848830002948f4f8071b0365824ec0ab6fa112c1]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 568 1764 [0x82914b62e914b6a594078f0dd5ad81eed7b50b64b7796fadd4365a9711d3deda143fe2c486e9dad0dd38dfce12a2b5735c0c59a33cb1ba30686e8c00b38e16a2b57e794496335ab8258cd6afecd7041b9f062c52c16fe727540283475bfe5f14c13d600b393a3ca540d114c6e7dac14c37fc9304c5314c3ca68cd6ae258cd61a,0xcfad80a77dc6f0dec378ded9de37ae1bd37ba289378de7b60a8de58a250de386f0c9d40b9ad543426f1f608208cb6ef0c118c42ef4210460823a52dc0a73296377e1bbb5bf621250447b8ddbad8ea6ff7edfb6118844009f8042d88171003ee52c2d9bcb046ecd6c6ebc08f7db9410061d6f1020823b6c4525a3744e5109f2,0xf1bef7bd8151beb0dd5aeca8785b0faac2ae8de380bbc37ce01c30df1ad81e37661a62b525536c6fdbf63af54db284eec5536fd8efd8c97eee96e0a11b7cb10ebb350429b604eed5410a6dfb0405fc283477dd1bcd82a23ace37be349cdeea12116e3ca241ef8c60ded86f3d6c114416ca0deb86f2dec56dd6f8de986f1c7182,0x5fd886fecbdca4f752a0b66c051c237ee375a4d80a381bb30a98afbc78df584b62e916c5d96501e3c37deb6ed6151bef05b25bbc6fbd765536e3c136028e18f1bf36b49b014728]) (by decide+kernel)
def stopd7_44:=stops 64 [0x66ea20e8f7d01295d5231d30515819ac0df6fa112c7de8e6fa199752376807440fdd45044fa5ae9e8e290575a2a15f436d3de4415d6899c8918e9bec86ea112c7de8e6fa1997523768074dea4022860a41285851e119f40291b168e66a1a032a877ab50018ecaa11500630006359d4733d0cd75ff211be8c1116790078e40fbd,0x898e85db3735d08960e50375a0c89c7432d4032304ad3527d0cf67548e9a9407]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 541 1791 [0x2805de41c5925548cf474e92553204ce7e2a90b65f826ac97117f904f49eee80e98b61386d37d3ecb718c750fa82242e518939d0c62442e290d04cd9be3ec1041196d20c1484cf1289de27dc47b94488b62419010b6205c400ef94b0b65bf19596094cede49e681302ef0a60386b66980bfbd8876587bf3fd8b2bdc48de973db,0x196d3ca0177838b0cc80e19fbaa44100386041196c0bbc09a780177b29e00db842e059190a50a017f275248150544bf7778c62282b192ca27dd0b80f0642942805ec9d427bf40f0652e3c40f061132991f6e03c1a58246db77df2825ca27941017f210c4bbd210e94485f80bf814f7493aa4218c27a3ba49d408633f55485b4f,0x58b946645803be174022e011b29718c64cb4d27a007fdcfcfb193b4c5a01d72007fd9f14714fdfde81971139f01472097561272982042b0778aca24279d1cf0045c0b909ebd4c1309c321189e0a10b102d1442d274384b82781778040bbc9e0177b20386cdb0afaa1a16fa44474232d884df80bbc0a786033d9fdaa44109e021,0x98ba007fd9102e190]) (by decide+kernel)
def stopd7_45:=stops 64 [0x4a44223fb41b0ed4030723e110625f006142ae292e8e4fc31be94a293e8e4fc31be44a291f5a04028704720f6c321f1c9f862034be393f0c94697cf6d3f1c108afb4e6a113f9eda7e382315f7331fc32d3220afa765f5d1e3888b3d6c6aa41ae852888a7d117574a4d07553e8a3b02c4733d14740b1209f470a43d0c40374f9d,0x1e000d5087cf6f000e67ef00066be1569fc00cfb777801fb087fbc0012230f9edccc227f0c8f844189f8a2f]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 463 1812 [0x6f28914481637f91a8081807ae799282d026ade203ae0118c73940f9fd8863113940d0209c23113940fd8a83ec4920dfcba1e8101056124808684510ef28e8e89451020b7fb1d12909020b7fb03b7fb13c60ba114484848e201472964bdb8b809881752c0404ed8b2ef57a048a229ae85ec1f6653ca27a0408088329e031605c,0xf2890d364d96607a56d134826b73110793e8adf552de43dbf9f9ab9487afcc3e90fbdeaade403b7f7f9b7e521f1eb73745c03ee2a1b04920ef744a417e80417794e709c230029dec409a778a7a412e505a14d3bd00eb893101c3091b0a7ec112494744a424081de532839e118cf0472bdc01e3191689ca24085cb78622081f11,0xdc0c761f9b6ef29fc87b0cd3ef384eaf9afbcbe6ba05465e51289354fdec737504e5f552faab3fdf6]) (by decide+kernel)
def stopd7_46:=stops 64 [0x4332ea46ed00e9bd460467d1ccb433e64d0030ac5a114f86336be001ce7af80033aebe007f211bebe0018ef2146c24cfa0091c354faeaf800739ebe000ceba156cfa0067ddd5f003f908c24df5d860a5f9001221aa7c3a0e36055b7d1ccfc30465f001c6c1e940a741cf4fa399f8618abe0050e79f3ebc00399fbc0018354fdf,0x665d48dda01d043f752d74f47155d2675f436d3de4ae950a1237d90dd42258fbd1cdf]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 522 1781 [0x359796ff7a4eb0f1cb701dbcefc72cd6f1caf243d93771cab5bc729dee3946b46b1e918390603c723c01e393e19c3d36c67aae8e4d8722c318cfd5d1c970e4386333fcf41e2158c8f38c47bd2b5b65191e9682a029d7638fef625a1a80a753e38f6f667f9ea3c42539c27077ef370726cefdf92890413827c5ef1c9727d64124,0xd8e4f83dbe39b6cf6a39ae49a71e1e3946b7ee0e890076d6fefc734d6f1ccf07a57b87dbb4abeebdf6f10ff7b79befce24e872ac3956f7989d7de2a92aa758e5f872cc89a270729c394e19fefb7aa4ea9d639761caf2a639961f756ed2a8e6592398eca148731c77751ca30e878e6186f8e5fbbba8e5d92a987c48e5183d3a5a,0xc3966292a89e31839ce1ce30b212a919e00e992212a91404ce01d3345574733c395e293a9df8e6f95fb3bf1cdf27a1247ba2275ce22738c7502a889c421a1d6ff29546b0f2deea0751efc483e0dbc763ce709c1cab0e55bdf87d7de239b61cd35a9516b48a68270729c394e19fefb78e6b8733d6ad45ad24988637ccf6a39462,0xe7b873cc2c301c30b41574735c397601006dc1192c2d5a8dfc16a39de4f28dfc1aa39de4f4b9c49d139411475dfdbc765c7f3893a2728bbba8940f0db73bba8ecb3dc72dd6dd8f1ceb2b4002b60492202f6108626de210e8911df80bd814f7483aa42bac27a441d5280aeb343574734]) (by decide+kernel)
def stopd7_47:=stops 64 [0xb0db4ff90c57c4647fd8814e9f4285bb8e67e19afa85de11833b8e66e1a40c3e57249fc733f0cd7c90c6f61073d1fc733f0c53e30f97c45d5d29341d54fa28ec0b11ccf451d02c53e86eb1131d0bb66e6ba112c1ca06eb419138e865b3237d0cf67548e9a940766ea20e8f7d01295d5230515819ac0a36fa112c7de8e1410ffd,0xceaefd3a474d6e03b3398e67e1997c024747e5eefb7f9ca5ee005c59bd22eb24e861f73684657]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 564 1059 [0x60e7b81ce713a7a3c1a9e0d4741dec1cf30e718593f5d50e92a4bcb7fbc73fd1e2e879b54cbc7b9fbc3cdaab11cfb0e75841f8909f76a0fbe42cc0fc1073bdac737c3a06113941d0304627f382208594161182c40e7f873ec1e6d5be02df4f074730c01e18df24aa3a29092ab7c4210558ce8e6d872fc67544f1124cb0c89fec,0x23a663eebea4f0c4ae7b508624dc121d2f03a560c49b825bf510c4a7c749c3a4604bdf4aa0a3c358c0385d80c01853e03a3ed6940787eda1ddb427d13945ce13fb3df2705ae138783501d704630746c9fef289fce13823c2a88b5c101d1727fbd1380e89849d74950744c2f7fb0743c0b0f78460e85859d65403f39c27371a8c,0x8e99921f5647c5ec4ac754c5186f6e0ea99088765b82e5882ab71156f088ea793c752d38d5d48ea3ad8ea18dc45127c455ac288611d1f5b10976ea422113c744a24dc3de6e3a7e16244115d544413e91d3b0e9b8a1508a2174559c287e488cdad9b8a12edd04e8f8b5120f85bc1d13e254a2040bbc474cc7dd7d48edd489f752,0x6e3ad64f01d6b03acef56a79550754c0eb181d572797f941d5f0bcb4dc737c38161d5b0a7dbada94f56baf5c630755c2d728c37b74f0b53ca79d54f296fc354094f32b2cf2aa0e99958b97e]) (by decide+kernel)
def stopd7_48:=stops 64 [0xd0db12e8e4f43053a5d11757c6b50a553e8a3b1f76162c0cd6541b12ad863ac4a950e28f67e1629ec695af86eb1f3e89af85db1fb7b98276d7dfba116c1ef6253b5f7ee986be112c7cf8e35f0dd71138f845b418c3ae98db378e72f0c91d3c3dd5bf20c76b45f4890010166f1ccfc32455fc8317d8045f4ffa91ec00e74313b7,0x2438a24f8fc36d01bac7cfa2609db07d5af84599fba483183e5f45346f2491d1f53806874ee393]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 652 1883 [0x318459df5489e80263083bea924d13289e3198e9e04960579dfcf26e2c075c03e640af3bf9a261edf6c06dc90133b21c099c203c601c302d201d35ba41f04dda7802c611ba26afd9944d594b5daa6ac51f64c74edc1201db24eebbaec1356088f9263a9f14d5a00fcce3e525f439d5cf221f8202b6972a28aebe1f7602ce4f2d,0x135c8b0392cd85aa7d13cc5871684d579adb616a24701b77b109a8b7ce581338d661c387b65330f7a384299d4fe44020f645ae550029c64dc48099c6f9b68100e9b21c381338930e2cf9aad5501e32eb50473204cef61f1514d98b01d34261c3870eb15400a7643de2149e4e53e02758588900acc3a204299a60a0098c6e1b81,0xa0eca55d8a79be53c5d80b1ad0f6c5e7abaef39f7a6a09e21ef37cdb18c1101db242dd6bfb2dcdd3c5b07510c6604c6281c58c1553c40acc8102a4cbe608804c6371130dc10e2d12ab03501d731950098c02a7b3ec446a3ecc5c264332b997cd0e650df2c0541002a782b9e4dc4f9ef1d122c13f90169cf332b98b3f986f94fb,0x42a74ecf47ce7f9d69067db88e044990036ec82ed8cf11c3808ce0070c1ccdb1603c60ecf32eff78b1b79d690e02605e5523a81c2e4512bb71bf11ccab04cbfe4663b13c59384b33ecb710b39c2702710ba32e891f600a38440dd21fd8e89104a2040bbc744a424082de1186e3bae253c1d83af91da3d53eaadb9be5da3b5ca7,0xa387dceb4fbf9d63a024b0094464169e1cca7803e601305ec34c5d2608a79b889a49f]) (by decide+kernel)
def stopd7_49:=stops 64 [0x8cbe0049c2acf8fa19a10ec3b71c87e1bac7cfa2609db5f08b53f743180873e5f68d46f48e821cfa9c0345a3b8a2b033581c6c0ab08763fd88c844fe189f2d70887f512c51100c1c8f842bf50e61c500d127cba393d0c6ebfe8f4844fe393d0c6e8d98447d351608ab1f30f5001235bbc82251f3b70ff923f50a42438334fbf,0xb8b378e67e1851597c733f0cabe90335abdfe602533b844b0733f0c1c6abe399f8608cbe0038c364f8fa399f8612765f45d57e00ad557c2258399f86]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 510 1127 [0x492084089f34ea8f67908113e487542e90621447244dc2304232d8a2384fb2df3a2709c4182371121ebd88635c8dd27a38fa8222fda9440831a6074fcbf2a8f6586788ad2a118319e074ec5b3f0a8f65814579508c678858c6581d371f7d4e56a83f06baa84a46e3d8e013f3a24d756de5e6dbbe70452dcdf5dd800a3877ef2d,0x361f170f8992b6befa8f8787c2c8e33cfc2a79d51f070f81858f7fa5a53e3df64bf0a80f7b86307bcc0958461bdb8ac3752d1c6fc58f79958f77876209e583dde48a5b82e583dc61edf0f7587b6dad23dae1ee72157721ee3278f6f9ceaa48f6dad8f6b9d4bb779d211374ea4f7a7ca21da100f6993c0dc109f1ecf1ce20c4dc,0x6b6ec471c1e37ce8f1be3e7eb69f11b3078df1a3ca23b7d2669b608f9d92e69b608f9b93669b637c7cec4bd47cdcbdcde71e3e66047b1c7bc796cd0575c101ec70ec67bc3415b745fb50dc10458f9793cdcfcaa3e3607bfdc7d47cac3e4e3cfa8842d3c7c5c238fa8f91807c4c9713501e170088e33edce56a2cfcea3e3eb63e,0x1e9e036de1f575fe1ead407d4c37fa783ead53c18376bc5d8cbf93c37f172c74cc27f548e9981be03e9e01f4b00fa7931cdd1c8b0fa5932cdd1c8737c7d3c4b547d2c1f1fee3e66faea3e7e1f4708e3807cedead47d0d10d446cc03e6e49ea3e8]) (by decide+kernel)
def stopd7_50:=stops 64 [0x2edafbf6f735f7ee845b07bd894ed7dfba6183ead7c2258f9f1cabe1bae2271f08b6831875d31b66f1ce5e19236780507b9b7865b9912375841014801adab78e67e19235f0f72fe196cc8117d8035b40b8afe2568ff7a93fe250c067b1cdd9dc739b867577e9d23a6b77f980eccee399f8665f0091d1f97883a3fdca421b08ff,0x51ec28965458e67e28e8ff6162863a9fc695af86eb1f3e89afbf6c]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 488 2006 [0x82649847d13745334c03fd4dd105fbfa57e97dde53f9292a6ad7d4eff90e5765251d4d4abbc805f83f104056d2e11f15a7f5800879583a2b756fe0269f729bff7f4f0092c09a7990e3bf94761d7ba9a69e8984fd4d3ae69aab7c307c3b23f95bfda2f35d619d7afecc8b5c0d135b86eb2ec4f0b53ca6fe9e20172d58b486b494,0xe4875782829ec071e0e10ae48b4f94e2c445334c02b30ea482203e6024b0049601f32161849a2627a007cc24904f08c4f2c2a71d4dd003e601f364580eb8b0a9c7544c098c0701b75b01c300e98c8701c30b01e300db8099c8b70f013bfd3ca0125a134f29984d3c25304f5c51fdfdde65315eff49abb4eddbfec43a28fe266b,0x932f99cccf669f3166603e60153d9f62160049634c39acc230153c1d00a7e59179053f0b4f99024b07cf988495cc3d983a8f3160125b2e8901970b45987279802d3838b5701c31acc3871080e9bd8a587299827b9d0e0a10213645848d964092c0386280496c80db8321c380e1838b01e300dba130e1c0401c37b10bc870e12e,0x137d3ecb7ca8f54a7bb2d4f2ff379d9ebe53d6bdb85eba6663b4f0c4765d76913d43a87e476877de03b6167b34203e60e5127fa677318c42c1403e6024b012595384d7661c580ebb]) (by decide+kernel)
def stopd7_51:=stops 64 [0x941f338e4fc3095a5f1c9f86d497c32d1fef22080a54ba1ada067a16da39ba7f48e99f8afa3fdf64a954a934fe91828acfc2c4335bdd48a24aa39ca547844fed838c365be96fade8ba9f95a844bed849c2adbed46a7f0c90ab63a2ef6ee14adec38c2adbe88babeffa35abf94aa7d7dd8a3b3f7dd858b12ad863ac4a91c10fbf,0x93b2d3807447e7cce393f0c2be97c727e18afa4eca5e395b800d28f95c727e1841d2f8e4fc315f012]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 358 2084 [0x15c340c0fb14bf62b996ff9550f10f7c23258128e03c24c3d0c238b3fbc444ede43c3ab7904df47bc43d32c0c356dec112480e43ed832edbaa1d543a878125b21887f6089241062848320c2149ef08c0c353dec11248078bab67af94fab9a7bbf398b5c2dc2f5cc9a780f9b2e89bfd530e09f3e55d0e233f3ed53d07bc07cd90,0xb485ce2e798cb758c968230582e516b4bd88594d6bd82fd885881968a3159462b35c566e49bbdfd58bb1ca721cae11d2fbbb51243c2fbb049d291f761e9563b763e29a7d9ea6ffd7037d7d63ae028043c028e00f4f74be0bb49fac1bf91cbbae5fcdd89e5fcdd137c16fe118df0f4720452a49e43c442a89a745084043dec5ac,0x98cb708c4f1f64]) (by decide+kernel)
def stopd7_52:=stops 64 [0xbd2af85880487c361cabc3dc32d9bd21efb33e40f74ef7a019050cfd9c2c52203dc9e001ccfde000c1967cbef000e67ed8335f14356435d6771ccdc3067b576c8d660019e5b27cee52e578e2614fea647f1c19e9fa3583f8648e0ef41eee065b991238202c9c3dd8dd20afb939eeba5671ccdc33577d3a466e47e601d926cfe7,0x7d7432271d13b66e00c37047bae929b82daeaafecf46dd7f6437a75d44c7f72df30116cbafdbe8b7dfb61]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 760 2105 [0xc8cf31e6089d19b3d65323b6fd07face7ae440e2cce5a8ec9327e78cf31e72ce7a9a650de13bbe0233f2e6804ec6b35f9c144620052c9fec49d92d7b10029608cb7431809fb35f9c046c19464071c030d9085bae5132679734f39aa0ef2030d8faa944aea66f9a8c61394400e3bd9ae3b5b6bce82311ac0e935be75c113465ba,0x8b79bbf7abf98c7c44fb12b99a7c4410fd09450051c3ec7ce5aab2ee671d7de519e2028e00fd597b3392a05a795c261ae3e994c6313ce8e313ce022e00eb3240fc402ce0470660759932e47c77f0484800bf7b044920863132e51bf03f04c39eb39aa699389698b3d673d5130fc25dbf0119f8f34027604c9335c9fd8ae5dbf,0x12034b326cf08cb39872d55b01870832b22f623254d53e6981c04cd4cca6aa7f3195447271038f24f8eb128453242d4a5a870c9467a3abc29ec02759d4268664154a2a9b7522faec613db918565dbf0139c8fd9cc38aa278ac9c9704ed6647c56d196ea3e49ab1df624f18c5627fb35c4877ef77d2b417eb8e8241682b9728ed,0x78d0996cd0088432021af30f7a9916532cf165005384e7288a69cc3d6b93203c65917b0399266a5cd726981f534b210d630664ad4b5a9d95cc835cd268c3987654045803c65910466492a9655caa79321cd3439067716330e5a82d003c6af991952b2a71d731c543cb857cc8ca955538ea46f598c400c585354c409633392a5,0x92e1182118b96655d4c9a9fb5cca750062dcf0091c82304e5987ed4164a95018b033c01c31575326a8054956a036e0099c205994659e6514104e7005dc2e19f1ccfba9f9594ea640d2c0a60b94c9e6773c8654a350061c091384e9325998cce66088cf2cf27ed45a32933c0c6c22c]) (by decide+kernel)
def stopd7_53:=stops 64 [0xcd2d40118d975d860dc16b703fd138f8b5b03fd6f8050155708960e0ca3e7d1304ec2ed57cf0d8f907b0f25ae8bf80602255b8728f8d7a83183aaea263fb800fa9f17df00044b8f439c0dd6802271d3b135d3a770d5dd34a1dc1cb08b75d2875061cb65f443dea1a4b1184028fbe0008971d870671d1a565d0c1bad004460f9d,0xde9aea247f71be6022d2e8b6aaefb7d15f7dbf4852683aaaf8d6a14aa5d14760588e63e28e816297]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 700 2127 [0x326e61b1556c086ec83f400ff8970cb9877544580f180b2c5007fc003fe4436ee719e8a20400ffb3661df505a01e300c58108c9d99b358c2a43ae1600ff8a30091d3f30daa82c8c6a05962803fe024710e98873c518950cf3e644d4a7a86dd4f0a90e58871c0b174ea465501e72018b10d78867c50866c431e218310b38856d9,0x3aa2c8b6a003fe4525a00c6c1191f3469d4014f10f1bd88877c43b6b62243ec879867d4b6225ca08903199208c8998685510f1ad82adf173346b2330d3a96c877c2adf1f3352b6e3666954876c89b3c939a7fde2042642ad8cf47b780538020f249599ab5044c97f64bcc59ad522eafb1003fe17120109998b35ea45f5044846,0x7001598481bf07d999351715549c86fc5102e10dd821ef0b087adec17ef21b733c4835dc318ff30cba93db017702e0800a7040cc5999522ba80c390260cca4a9b8c59501f302c0470e69f21e701bd841f801658a098f33b2b2ed81238a738cf48062c3199330edaab603fe02cb0c641cc336aadc091c00c58062c0165bd90b33,0x9ae69f896a222054f0eb1233d0082a78014727558db331ab1354a10e1bd82c17f620045c2008ac10ff8dc008ac043f642d1ef114df375998f50de27aa175127951476780b98121f7043e6059443cee33370a84414fc9f159f80cb8879c015981084ef3169f8a2a4e2e043e64213ccd27c164535018708541189ee693e4f6c017,0xf27c221b0110b8220f14221311078451144fcc62e729ce2e1189fce0045639c1f627fbca27f3891b86bfbd9e240df830cc59835882a4e2242318c730c2aab6208c1286e440688aa43a6288411058881c0a9e00bf0821cf2037659987588ea22439669980a9e045803ae0153c62d520147110185a0075c33ccc4ac49528438e4,0x11199003be222b01117888ac11118889c444628c221711099631110f822]) (by decide+kernel)
def stopd7_54:=stops 64 [0x85da5f74786ca9d0bb63ee883c2ed8e8f242ed9777348b1b0bfb0375419129fdc17697de6e1af53cdc18c1cf975123fb87d52fd4da570dd62263a176cdcd74e9d86aed34a1d8396116d74d5d4f28720c39697d123fb87bd2f9a4a2308643e34a974306eb1e75eba19131d13b4060bb63adcd7494d82dad55fb3d16e86f460fd9,0x118d2e8b5b03fd131f16b40ff4aa34aa14a9f20ca0281a54be183758f3ef5f0c898f89d]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 392 2185 [0x632007fc0900ff88a3c45166d6ae05490ab4fd40895c449e2247112183fb08a1c508a0c44be1003be2283081400ef8227f02c227b044ee2273247188102c906b4fd4226f11358899c11298892c447e223b074044c6225f046112d85912b8894c11278224b0448e088fc0264486088fc447601314d003be223b029911b8222f19,0x42e1151859444e0456617bc10b0160b913d822a773844ee1022a700bf791398a20898c115785811588aadec16112f822a7228822a302d1394f7941620077c0b82e1182c400ef90045610453e229b27ca114b9003fe229714420225b02c4a3089fc2c01df1c6114988a4c3a6452622932463a6118801ff0c620077c0801ff1422,0x48b3c091478022b06e459e008ac459622cf0116588b3c508a2c118845106e508a1d118045668c4022008ac11558dd0284459611037a7aa118822c7116188afc2c8aec456e08acc5114406e318452e228301157816918453e13fce00456402d1ef008ac20416008b822bb115185c22b7084]) (by decide+kernel)
def stopd7_55:=stops 64 [0x44ad4aab21c7ae80cd14747ed8954729f0b114747ef02c4d654d87168abd0b128947eae29bd54a5ea6643919d016263a8fd194721f0b128f47e9069bd5390eaa54fda25557cd6482c4b451f471ebb1b8668a3b1f92ab1f35950e2d163d0b1289514cd88cecfd19403045d1f29341d54fc6b48714aa3d25537c0168a7d0c696dd,0x6a0a74fa48f3d3f9679777f9ca50ad417a9dd123e8d28596ae949a0ea9be22eae949a0ea8d6a7d117574a4d0754a551f5131f4693001172cb3e5daad]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 393 2080 [0x7f8a6bfbc4028e29ae7bce313ce81137377ef5edfe88b4c02a784804630829c455413c9c2bfc2282118414608ca96c018f139cf12017f6104f8236a2786f101470411e7645a6516bef01470413677ef53d5567c480a3837acfcf754904b891a81380a9e114108c209304954b64e81228540a11c62ca3749e4bae7fb1657ba4f0,0x24512052054f0c6105b910d51403ae08b9c20863082cc10f556d2022e737e1182415e088aa0078c45c61624510908230422db0ec8b7dce00a3808b7c7383ec4ff7916f80dd3c5ce13815fe01d707d8bde5ba014702d704bdf6e028e445b622d76bddfbd0840a29ef108cf7d013fb2dc17b2dd02914b7f633d2014706bfbc405,0x159b104a23818b0157ac5ab57ac41422a740ad045d608bac081228902451]) (by decide+kernel)
def stopd7_56:=stops 64 [0x74fa95e9368de93b2af1d323f4deff66d29fc7ed2763e5f56a2acc7f3dd4de93b2af6047e9bc33d7f15f47fbecbf86da7fca525f246ce9ff62053afb5625fcaaaf4be642e7a84ef73b4fa7be8f320a1b3ba4eccdc6dd427710749417a9bd2256a3f6fdbfce5095b122d4204ac2f53b865a3fde45fc41d1fee52fe1b69ff2d4df,0x360f90cf2d93e7f57a2aecff5723db47a02c72243e3f36915f4f67ba3a69bda4c9f8c4b06659be448aec2028fdcfc8fd37988a06da7ee3a6ff6ab]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 277 2235 [0x73a33ec4f420052c201f64b35c16b3d400a5810017e45002fc82a18c967a540296100fb25a05a35c16b3d46b40b013d01602d12c25941701408099508ca4515cf423158ac4a00a58043c8e21588130cbe2101172c40822e5fb114560940c057c02d5866b56510b96ac50a1094e2320afd9ae51582b28ac58afd82fd8af59ae2b,0x51fdfd21217fcd009bbf62292cf500266b80296400a58a2c905520ea208ce74ef9ac13d7212a9]) (by decide+kernel)
def stopd7_57:=stops 23 [0x2b145f36b0cb4f67be31286c286ae6ddde10a86db3f74abad7c50d7b90ad61a9b647415fad8854d75bb909a7f583912fb61431896eeff66d65fc66720a19f77abf6f]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 78 2239 [0xdb14567a062b14f24cb5564982014702249ca0822425e07dd849382cf8892819c66fcd61c9cca439ce3158aca2b0565122]) (by decide+kernel)
def stop_d_7:=(((((stopd7_0++(stopd7_1++stopd7_2))++((stopd7_3++stopd7_4)++(stopd7_5++stopd7_6)))++((stopd7_7++(stopd7_8++stopd7_9))++((stopd7_10++stopd7_11)++(stopd7_12++stopd7_13))))++(((stopd7_14++(stopd7_15++stopd7_16))++((stopd7_17++stopd7_18)++(stopd7_19++stopd7_20)))++(((stopd7_21++stopd7_22)++(stopd7_23++stopd7_24))++((stopd7_25++stopd7_26)++(stopd7_27++stopd7_28)))))++((((stopd7_29++(stopd7_30++stopd7_31))++((stopd7_32++stopd7_33)++(stopd7_34++stopd7_35)))++((stopd7_36++(stopd7_37++stopd7_38))++((stopd7_39++stopd7_40)++(stopd7_41++stopd7_42))))++(((stopd7_43++(stopd7_44++stopd7_45))++((stopd7_46++stopd7_47)++(stopd7_48++stopd7_49)))++(((stopd7_50++stopd7_51)++(stopd7_52++stopd7_53))++((stopd7_54++stopd7_55)++(stopd7_56++stopd7_57))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA (LA stopl7_3 stopl7_4) (LA stopl7_5 stopl7_6))) (LA (LA stopl7_7 (LA stopl7_8 stopl7_9)) (LA (LA stopl7_10 stopl7_11) (LA stopl7_12 stopl7_13)))) (LA (LA (LA stopl7_14 (LA stopl7_15 stopl7_16)) (LA (LA stopl7_17 stopl7_18) (LA stopl7_19 stopl7_20))) (LA (LA (LA stopl7_21 stopl7_22) (LA stopl7_23 stopl7_24)) (LA (LA stopl7_25 stopl7_26) (LA stopl7_27 stopl7_28))))) (LA (LA (LA (LA stopl7_29 (LA stopl7_30 stopl7_31)) (LA (LA stopl7_32 stopl7_33) (LA stopl7_34 stopl7_35))) (LA (LA stopl7_36 (LA stopl7_37 stopl7_38)) (LA (LA stopl7_39 stopl7_40) (LA stopl7_41 stopl7_42)))) (LA (LA (LA stopl7_43 (LA stopl7_44 stopl7_45)) (LA (LA stopl7_46 stopl7_47) (LA stopl7_48 stopl7_49))) (LA (LA (LA stopl7_50 stopl7_51) (LA stopl7_52 stopl7_53)) (LA (LA stopl7_54 stopl7_55) (LA stopl7_56 stopl7_57))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 64 [0x306fea18ff700099fd233d0013acfae99e80acc306004118f821a3ea42fd5d4803a2a5708adf02880893d1a2a58cbfd6e8feb6c56c8ad715aa0508c0412ff5a61fbba18fe01772c8205752b441e587f0119bb927a1808aea0f2e325678acd15962b241518fea1002ee59040b1a0a8cbf808cddc93d0c0458d2b1c3f808ca8ffd,0x847347f0051bbda8c8a6e004142c7808e31d126526]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 990 1015 [0x20dca0aa790c8e88251d47a2013d29e888128e8817bea97a26453dd51328e251bdfe1aea47b6a20686dd28cb60206ce6893d420522891ce791cd4f4146e0ec40d9c511cd44b46094f4445114344ab3d58e99e8408208904359f809448423a406e4761c42588a0864779122089095084a3d2a742310fa23d422970e789f0e01c1,0x104a09eaf62434b4abd11144519c7759ee38a28843a33862cfc07d98e22169ea579c65a7a28cc7c726500bc69c4dd644ecd625386f273ca0b82244631215347a1946b2990f40b21a514b31f250412d1dd67a09144027b4e97a265081794e26eaff1de514e3a2088e21068b26b079e08ec4a0594214d1e9454d09085421d13d4,0x410439e08efd81ca1bc4109883443fd21c994f8710410438210705335d80731c3870e7a2519e945ec43b27299f01282505bf04764e8382ce1a24a3a8f52b8c49e951a6841947a5325f1050ac82833f4725e99f1c4511442559e80a42111d54437b6ff03f29447352828d12523106e47624f3c86262431ca216bdd3d15e11893d,0x621eec8679e4cd664b1ae6ad3a2d69c806d93ba4c45133a1d34575fcca6473561cb1af821911d65d3afe4ffcac81b9672d9b874ac5ad3977efd755914cfff4cd332d9f2c9d7d1c55861f01ca34177913939c14ac30d1d93f9ee4ca299670e083a381a6e644ac30dcbb1f72a8e3bcb399f5194848884106fd8841b87114cff3cf,0x2038794f415ac3102feea20d0132917f5ac88762981b9416f9e4435ccbe3a0e4c70474a092]) (by decide+kernel)
def stopd8_1:=stops 64 [0xfde08401727cfa23683cef13fbfbc8408e920186816a991e10257581c4245fc0206ee186816a8166bf88da0f38f704597fbc048025cfbed748ae715ca12a3234b86a8c8d321fc0044b1e001ccfde000cd7dd046126fe294008463efae0026c146c2a38ca0047a80b78c95c613a323a383a58c10b6126057b14300088c7c4737f,0x2bb4102c4705fc30d02d56f11b2103ce9]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1261 1105 [0x9f34268e80bf3d339b87324f1e6b5a41080386eb06796703448eca3057b10a1106e4774b3c88a1987891231c1121191fa54e132da5614b3d6272021643b2b9a0d1289a599acff04cae749a0c41d6b21eed13ca105ebe4f314d938fd66131c9fecf1f87eb04359359e5fac305de47728e78b864dc8c7ecf944bddeb0ca08224f4,0x7329995cd9c7444f8cc038cbf3c103fbbecc372a93b4c19c71e62434750212a1173d983b859c3ce2e608c675cc9b98799f3ebaa3a177666ce9bd98bbbfdd3761348d94c3f280f9fc9941c4046c20ce21dd98cdae6ef37b98e493281c6feace1665a7bf547133abd9a76d8872645cf0cf9a760682649f5c99e7f9f9c79dbcf2e7,0x99cb8910b3e52e66213a10854dd376a66749da777331999cc5cfeb98909c2f662e084219384d3ea6e789ea77f33599bcc42fdb3120cb3ad9828beea0f4e4dc1022ff346e501dde4ca7f239ce4e6e9da65731df0cd3e89a5b421329fccccd466df3134593a4f24f31deb4a37e4cb1950e8e7381e3cd8399bd88aae4c8e64f305d,0xceae22116e2ba1216e9c453f142444bf77881ab1f3a9462444fcb7a7039a25fbbc24d5fdc494e39591095e43d9ca5bc86455e84511a9f8ef1715d9d0206c46dd242ea25748eaca24970509396c4233d2884f40450eca4acc3fd6b485407fcbcd1c347412d4087615f5f98295ba0a0afb0cd9c11d0401170220de3b45b32f988e,0x82a04080decc8ee4a67f2fd2d1d47a02540a139648cdeea95f018308f7546728876582520fa9e8891ef436f07d4d288363a69cb101ea96707d4d0d8eed854227aadd5da89c826ae1a6acd122b953d428c19ab950b63b113f566a33c772e9809ab209f8abd4979443a2447b09ab8808cf0fae2bd5c9412d044ab046a38faaed50,0xfdd0a9a51d1212d5c48157e3928e8692f3dca2b8b8fc25a0495ecf097ec43b1f85f8284ce2ba3abc8fc0d8a135afca094011b0463b2ca7b8b3c9611fa010441ee2507c04a08834ed880930778273ecc9e884191090ca2828376cf7d822447bec145f8ef678e8e4bf3d779ee21023a19ae21a24042fdde0229ab0443a098bdc44,0x8929efb402629884839beb50ffb749f5a94472884cb10942a050e89092ed194a8c625155455f88b32e897e3bd9fac32fc8a6a11f94f5d2885487559c4c729de232d5fdc76d241aac62457ee854567bcb0ca]) (by decide+kernel)
def stopd8_2:=stops 64 [0x968af315e21a841ca8fea1002ee590f208478bf944041a29dce54bf806ee21bf826ef31537d121414d0d141e410aee95de179c252fef000e67ef0006407d7dc0025a8741140062ff78010103e7d6080030d6f689f430d3f4eb1fc005aadebc61fb88785e106f63f861ade23683ce59138ff401ce9f446d079cf27ffc9ffc40ff,0x192ddcc4c821bf8254ddc4850534325079040baa1]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 1209 1181 [0x137bbc5d1242f53722f04c842b504f411b1d108c37d38b39ea0b6614e021b75e3101e673f714c74f413dc4ad296498094671f44a0f010f710f359833fa208a336cd664b509108e80403ed88ecca0f7339a42210861397e3bbbc1057ba1250d1d0c2fc77823b8b10a7ac43a098bdca7393a11ef108a7a18f2cdf6644e4a67f6fd,0xcf4daca33ed08486daabd991d96626ce6f1395ee6a11b6eca0e453f60a104051bd6524ccbeea2429820d077d820e4ca0438ea399a1cd3f5538c7501eb3d28c740413d043267d8836dd06a21cf66af27b356a33ea894cfb114409084b44a7132645ecd4b4729c9ebd4de53250ab28c83ecf52b6a39e94351ea540436928c48a21,0x2353b61435e32a8d04deb8ca8869506f11decf9635cc4420d9e97e71950df2651545651945108c143c5544a1bd535ee68ce23c5556263b6c4a1a8df7a6a7a6e85b32f92c3c819a1db7de9ab3c328cdb3790f32f2d7265d239b7ed87ba7ea35d0c9ee73fca3dddf4c067d6c3e5f98ff776241b15e0b8e8ce69bdde24b67355e1b,0x7d99f647cb82c9a623934f224412822984628fd683c464783ecc8464799128ce8a24246de254e8c6096f043ee1bf60e759448d0445114b47758ae8a31d422046a3d110ccb44210224ce8372c3fc173893af784f553aa89007e809d0801343a5b3f7c4aa64a6544f89db27ea089c0a0a84e249d542310805343a5f30164ca4c9d,0xfb79a7ae9269294a881a7ae8464782031109c88928ce78291ed084ad13d1f18ae440d9cde8c5ea25a3079e4792f03c5356210292018814203423f7e1bb7862288a2131e08221b48e27a3af7fea84211c3448cea3e3f259261bff5012890088a228226deb283c79b912b5c99aa07486aefede06ac144c95288494197173c23123,0x4bf3c132899bca1ab26b67120cb88e32f23f8f044ca093cf20a98e882692798fc6323c430e67dd2323c424132645083130b781508744b7821f705fd8390fd822288a5a3a192d1463a84885929ddf10024e3d292e20fb2531d04051e99452b5328e247b]) (by decide+kernel)
def stopd8_3:=stops 64 [0xc0ac303cd3fb060098df43a55d10d549f5227e017f889f8840442e8008210112ba5808aff03b63f885bca2264044243a103b69fc436f04bfc48662a3e7d4c8088cd7f2131f8d197d15c57e8afb15f23f96410b79444c8093417f10dbc12ff14d98a8f9f532025795febdc3f72ef1fc0064aef5ea0c4c0b21e4108f17f04192f7,0xa18ff700c2cc10dfe83025d52fd6]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1178 1253 [0x95e71895e5a2252bce3122d45128caca592828d782e88f8be9c3fa664d6ce1bca70de44108c8f8538af44ca323a84223e2fa7979eaa6b9329c7448f144333d97867d990f35a5df85a3a5bc10d8b16758877228f104360bc35d35aff7251d0d19c8f589abc7e2cd065944b3ec1321f10642de9084217870e1c3aefc10f1e24a71,0x93d051e8098a71e3abd921d404a21087de782c104a77e5bc5ddf56b0c490ea3a1191e902ecca07f3ac8f05095006083f88a23bfb788a228ce3a1c7809ea4220523bb3542e874433884869ee43018f762a025191e22288a338eeb2def188b7d91e819d0ac2323ca205ca663d14561a24f7299565129782b1083448ae51539689a,0xac450577e5bd9f95621d0d147fb16b90cd7251168689328e31eae6a85ea2525e33ab28209065ff420c85bc500fa8d30dc9a62fb3c82fcc494f788c8f1d12c9a1908c51e1a47cc782e80f9948a08a67a6994e23dcc86504533d34ca703108344903557890884d8e88715e22422111d41d2bc6311448744a240440825004bc0bd8,0xf4b24988699bc9c7690211dca7a645317fb167c328b9cf5020767323ec9713f2889cf65dbf04ca27eaa604e8382ce1a24a232298bcf4a7be21168ead6189080ece643d0274ac3108344802b608c7501a5718280c4a246338eada69eaa69471d52828d125e32d2ae438756f014d538f1db4b36ab189023990724792c3e31992f8,0x8fd9cd056e647e0d9cc3421aaa887979908f11d13ab12478e40ece643dc115944941040f2f331e27e80d589291f4e222888f133f282973c88479bfe3a0820b8227504343fd20e21d1ce68aa61cdc38479bc987342ea229945931c5d1b9fa0dcac7424242e319ef1e8c73f9a7cc46f06608461b4ef8e53bfbc4dffb10c667fd9a,0x39ca0a56188718ae4f4721c72bd9967c87f4c3ea1d1cdf8984330d769734f599e1b50e9247e40d590ccde935d880a784483572ce67d0465212394ce0a055ca388fb39781f6b35602080d7239147]) (by decide+kernel)
def stopd8_4:=stops 64 [0x22a4b09160e1d95258284a548d521a95229d87f00112c7800733f7800335f7411810ec24c18dfc528010547df5c004d82fd872aa94002ad016ea92c0c272143001e6fff93ff88e928d963042d849815ec50c00dfc26d8172a97eb610152dfc3ad1fde427f00ddcb3041465a4306004ccf0804142c7808e31d1265230254c0fff,0x4098a3]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 1283 1364 [0x82beb98415491aa497acbaf9ea3e9f503535267a1a26711fc4558ee653279a3cd3e6ab325f5cc59fd406ad19f4c88f964d15ae502ae4d8a81a9b206e59cb6edb669ef730353650908dcb382bdb99e73491d596efd014f267c82663327988d667b334487325edcd2b286d65337d19e5e07d5866dcd390135233a2d531aafb9139,0x69437fb947429b3cbce6a85fcf98792d50140964f523a103530a6ce2683533d64b5423f52e272d7d035320e1a4bf220be3a04a5410c91e20a669ea1553d014f19147a47352bd0353338a794d45213500d4c07402ce4bc7345085033cfcc53aa3d58997e82633cbc0fe99a40d4c873d4ca0e26773419a2cc4975f7b9ebc4cf4fa,0x8cfa98af3e7ac3ca49511a0e7cf586640d670b75868d03537b91dca39e2e901a9b239f63f0d3299c2dd6195fbff54839a523c5ce78fe5e9d23f5c7f9101d1cf704a3a4b291fa10c781cd537d59e3a0a03d647da4df528c402523f123c408bd993dc8912106e4f480ae447ecc3e244a5c053c7a50dc8ce66550de1c25aa917f58,0x7f3c9705315eee3539e2f91478ce5bac325d7a06a6053f67a2138adc2a06a603a0359c58e0ac8ea8a10a0348daa131f2fd1a8cf746948f47a9126a997ce16625b3fede69f8b3c26a0ac4cb3fc423d00d4c8f319c42813758904d1e709da7a98af366081eb3223807e6cf58606a6319926523f473c5cd819a2cc1354c509da71f,0xa0083c5044d94d08464d19c7b3b5407cfe4ca0e202361012d0083c8e2674856543c7a1ce36606ba041ec926503880cf872533733646a08346312763d90a9cf1710691e14b52f2aeb235017e7a6734a1271eb5a65f9e20c5aafcfde1661ede68b7ae59c0d124b28c42084621402901a806a60d671331d88411f50f12243ac3324,0xdf5a4174014e035342cd1e609d55cff3c4381a9b3eddcd36717324c509da6688a67273d69f739fe566a668dd4d6742ee3cf7296a9b68df9334454389ce078f367e68e3b37d0951c4fd34218f23992cd9c744499951ccb873c0fef3730d1daa4ed30671276a24347502102010785d2d2a9244d44b78b9ccc5398cece9e621069e,0x2cf94f79884e801170226c9d2789abd9fa6433f999bcce662e79615121387dcc5c10029e054dd3b4f5357f323992cff667733d9885cb1a890559b3ce4e7ab3e0ea07bb047059fec480d4d473326e59c85abb22abc0d474be5854322a6b5526f54761e9d32274543efd5c9272f3b99ea6433f450673396a56d5203ee73f0e28f3,0x63a1421084868667e5114403ec21ea52bf122825004bc08108c8fa4621040440459bd40d4c49ced661b90ff5ad25a15047dacd1c3474f51415cdd40d4dea9cd8665052b740d7a82823d8e6cf7330474128022e0434e53f6ee650de8ce66b3122bea265c4]) (by decide+kernel)
def stopd8_5:=stops 64 [0x1669903b285e351046a841641663368fe79822a04a9f3eca988be63fbc00399fbc0019afbc0011bfbc004261f7d70006fa2714c58810e8e838848bf8098bdc129ba7f608010b2084042a28fd820042c821012bed5a8fd88a5879074d86a5f00b7821df43f70bde3fb0400778ee824fe01772c8208852c2c1fa8fe00f71312cff,0xd178a358a444bc8590f2084784]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1356 1456 [0xd1d3d01120de0fb0d46e27a81332ea8e8e388a210e8390ca67e20919321be9d1be44ecd7ef9411253894ce467a851913588cdb10641298f928e83accfca202ac88264743794e1b8dfe7a8a538086dd78cd6ea6f1322b5aa89947128deff051acd506dd1c9aa09412738c351b83b103562326a891128c47bec48445101e25592c,0x683909a52f964a6689be9359fe413e1ca20678828de1ca1a9a01d782310b27a7ab202986cb0457f9f9ea420725eaf934a213f33f164428faeb8e5199f94667e55d5f6233f323ea5472ad28cf146f915bb24d022b51e9544a64e310462c83908cc7c9412d1095667e2b28c890faaa8dcb55fe3b0d47d55010da4a312289116fb0,0xcc020b24598e82844231092672ebe6e2247bd4bf62134362c4c013f5b9bcc01bb27d62acb1ddb3da042918b530052d6e7334f8039e479a7cd5d98adb7628f7d8ae504230d3dc80c4610e08fec679a93e1c74d3b25cbe1340c460e6f128220c461281ea310b27a0e40530d96531da31020725eaf9298e2510b869ee40e06f0347,0x5b1cc48ad881c781084021ba25cbc48dead3ca038f2339e49cd055fe49bb6dd9bc038f17150d9a628df900e3c6444fec594ecd0dee98071e0b668e900868e8cf6e071e3725ad476da0441bb63b94cb4c66012992dcca20599db122f60d2600b58ce6011b865aecc480808587d884afced9ff8e510212d0804976980336013b1a,0xc933c84e5042a08c489a4f9383a68c2a91cc0153189db0499e56e63a9be6249ca2570123997f9fcc01970a2fba50dc961bcb5f50fcbbca7f36c4d3e4eff39980cba1303d566eb4cd3e8218555caaaf04f68017f12c503921988da0fe60af05c7436385d4de26518554c808b27b884e5f57930063d6e1dcc308aaa65106a7cc76,0x57118c114c747dc360901a087493d681211beccfb2da1644529cca010fc67dc3a045121d08cb6086d7b10538db88ae22014e07f4221b1686741a18c620d0c8fd14961fe4b32d419804be258bd8688b4118554399cd542f9e7df2717bce66a15046254d3b2d909a30aa873399aad4ca20be794bb31d96e331204e230aa4730054,0xa33e73c043f3a5b8b4974344cf82080f58087e10d0dba52da043f08221b701711d04d5c00a76b043f1a1bb6839f9288124d0e8aeef142420436804e7a8fbbf20a3d47b81e8135021f815d2c63bcca0d952b82088285e25056bef7aa174510874b400a72bfbebbdea686d5ca24287d101f39e8d1336d34abbd0460a1221417eef,0]) (by decide+kernel)
def stopd8_6:=stops 64 [0x3fb4030f3043133011a6405f5a2ba67a82cc3cc10a5cf2a1f0b147d489f8043c821132022d341e410af6963a1aec13202235427306af4273a8bfa918fec6c58c8b171fc24c882d22de8ee099012fe412e11059a5f6c541820019b43910235420b19b4589a1c8d44049a244c48c100059a38166e9a8d3a59059b5aa381663b2ff,0x79822e33eb06]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 986 1536 [0xc67051a8be7aca246944573288591d05751199f01c8392d82e7be50a68c8f84a6518b754336ccfb8748379325196f4e33fd8b85474b55c424590ebdc54e8376c42304362010d883622043620e7a044ef124c6310edbc4f535cb579e85e44bf77a44dd10182395a92fdf227a72950411220d102eaf62c8e80992fc36ef5707dc1,0xb95ec40a102e0804c530f0448eaf62caf404485b94e2288a338e865196f4e99e8a210e8ce08b2bd0a712ae2118ea03114343682310180a28c54e5a26a57c462260264ff3d0c59db464325199402686c37bb99411d968eab8689b618e907226389ae84b3d41188f438260874ae76d7b1143673c4510ce3aae84a21f7e780b94e2,0x4d0463a85288c46ca71171140bb6ece1a27e087be59c578fb1229d11e89db8a54eb28410ee44aca08e4b558462b729c1c9412d0449e8a76c4a5a0f664504a0891d0d110a281f580f6658c48044f51665fa406821d439eb4512340fe621dd709ca68f3499a0a737af1d6715e208daa71743a21a5f88eb38af148ccf86c1782e7,0x81b3a721bddf284511364c5c399112282e0498a994103c4ab358b28a64321a72c10d8b051a0b595f8219171f88a0261a72c05c3295eb34c3da10ee80e1ca7110a08c36017e17b0416517e5b2758c11047ca248c104ae8cfa042315f9da333e9230bf114570049c523e022574252db4647c10fb86fd88773ad7b39c33ac7413d,0x23106c044e9cb28c64e5a32a5c053c0b99d7964c10f2e211fd9cfc9ee6b04275622108746304743685e7dd046665823a8a21084a5619f732319957139f6]) (by decide+kernel)
def stopd8_7:=stops 64 [0x5a64a8964e020e92aa211b87f00112c7800733f7800335f7800231d0c5fe008543efae0027f4b2509d511af43f963cdbdd7e61af9e67ff0bf8e8b08c6a37db233c8e5422f53c8589fcf36f09b5080b9a87df5c10950bcd16423fc43c6defef22a258f80b266043a78a88d172a641c4249fc03772cc787fc1544c7dddc04612ff,0x68af95ba19eafeff618a7f823714f6b825d3e86]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1153 1588 [0xa0946097cca204b663a0af2c1088190f2b884fca71140bb6edf729f2271884fb2dddeae2320e128c45f31d057968445a04051a221d31986b41bb7114e2381e2cd11c60c858a5b974e238ceae3ef4e8cab78c190305b11907218ff0465bd688f0b74f11895cf701903211031fe18f299100939538228eab8db117b116e53ab891,0x2891a228815c75204104cf82081100c4c52da0573c0c4c85d1412822474a0a06dd668216c75a33e510c8b85a282512b55c2a58cb79f16510234443bafd89de6af6a0648c323e0646da988322e741f74283e9f704f5d66872303ebdc10216d08f516c3e3a0a0f2d8321ed67182086edc4729c59ee0a350c89b586c178ce7b8859,0x97810e8c95b5e7ca310b424e3064cc16e5fb05fb8e86ca20d43bad0209cbf1dc58ce51dd6097bf3c362cf700cadac0cac5b890885f8ef17116c10065625fb83cf406561711474051442050268fbad141b681203412f743bad0284508c9784192b67c5fba48cb71651023500c93b5942fc583ee57e2ca08c8d8114752b8b84b,0x882819c63117eef4ffba27acb3041a0afb87cbf194f3bc652c83c13dc63cc32760f80cf82dcb8b9fec4328e5ee1500c9b8a20de16fd831de288f4650c087be9538847d8327e193b248326e431d604bd9ac1282205346078848810b6916c3c424347653569a12832461f7f609eb9cfd885de0ba404e087464bdad1443ee73d0b4,0xcd6e682311eaacc63ec1a1b4017ef62195b22fc10fca4b88840a3e025258adc23120cd766df89007e31832ae0653c04e055ec483df0b7ec17439afcc5c4a9c630654c0ca5809c0abd89020b66b431ce44b376021e45f74459bb619b1cc5085e021e46b10cb1880a8caf83c656c32ae010f0ca990ca3863dc327e0f6f9ee16c75,0x8cc9924bd27e331e4ac35a85410d488068e13f406ac662c330e10197724034708212510840883415820cc181211a2501ab04a24a0a197f2978280c448295862120893d0465ec32ee289406209442402e23d19737b94270196f0cb5946632ce13d53988f546608231234142579fb9e83315d68a246810550559eb0fe67fac]) (by decide+kernel)
def stopd8_8:=stops 64 [0x1feb8827d0e54fda1657ecc47f9c7bae0e74fa1ca9fb42bea1801bb963cdbdb7e5c78f9fb4a7e793f87297e21a2bed17197f50c007dc42e3c7cde1ca9fb44be2173c3edf65e3fc85c9dd82fea11fdc021643c8211e2596862a595868e5c3150c1001b8a5948fe1ca9fb457cadd0cf57f7fb0c54c8f0bf90c9fab8e27f041cabf,0x4020460c5ee0083751c9f865c97c3953f68af95b90033d4de1106]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1396 1630 [0x7bf4ac3b79a8049f08049c8a4bc668c09fad4199b09128c5615242317b1065066ac241424448a5628482b78608844667c91013d19a76b83346f36a21d10ce1a25591e333e3d49f36b2c3633360103288033619976b83326f02a84ad64afa4efeb2c060c0a11144200c2310ccb897a068327e086a500d06406ac4fc500d063291,0x2bfe76a47e5a29d18f407e824339e4958868339648cf28ce07c1fe3c4338e051e093a318e87d75012f08338613eba888e290d74efcb7a1fc4337e7520347d7568c972833768f58c41fe5066dc5044029e288765066cc912b5d1092838e0924174c768c073b00938d4dbd2b0fbf104468839d84334e041488093866bc95868e6a,0x34262833c619d77b106f48683c21a0b0848e220d0392340619df0ce9900c7e379419ff146228251033f619f72467cc5066ec525c4029ef6219ef28f1234067ac2256ba241019db11e2b0419e7248fc470d19bf0c7833fa090080cf18677c33b697882de22d033d11fbf1dede47f1e24a32bfe76a20934675c33a6019cf4be3c3,0xf0a0d223f0aabfdbea99e12f11a2b5b1fedf5960349e1a4b211419d712ca30691c34864210d1f8b4a0ce989623d1a3b77e67e346e0b7cb08f068cc283eae3d1a20d0f920fe0d178507d5c78683436483f82e1e8d198cfc68bc3a0d1599d0ce78f4689c3446b7b6cca22821182343e33f1a1b210219cb1e8918c41bd11e342e28,0xe6173a3de67e34ee13d1a6b080dbc508f7c0308c012f0d398a08d37840d0fe0804bc34d6101968fdfa9756f107ec434761fd15f82a1842121a349e1a4722bf420a8667834764346697d7e072c150cb1854346e1fd57e34ce1a630d2f81a5b0cf042842434692c3486044a7be0d1b81a2f0d2b8694ccf039601ed9ae71f9411a3,0x506068eca5fdf81cb07f0687091f8d1d90d39869ac025e0451208624025e1a9f33ca21a8f0d438311efc434fe068dca5f6f0396020b99e634f61a770097911f8d1b9035361a975bc1144821a1fc6a4c351e019e3084084297ec1a8b0d439169419df25ef941a6f061e8d418cfc69fc2338ced8f4699fb0689ca3ccfc69ec7a34,0x250523120897f8d679be0d658134c3a17c040c67bc3b48222104d3080d638435860f4823d1abf77e7fd51abb5bc747fc141a12290841081422de1ff61b1ab70af1ab30462501a046a0c8561e08355e491f8d5381069fc8561e0b820d559247e354604e306abc355645a033ce048354e1aa30c608343846a4c35164025e436f43,0x16611414706bcc20d7785c36919cde116612060cff97b0411bc6bac16c01730d6f83635c6173a1200a986b9c2bc02330460d7384850835c610461a1bc02c30d6786afc903566f100586344356e484621085ec1adf092389bc6b6c21ded402332288e8230d04021f228846b2c3576481b3c6b5c35a6470101ab324021f1bc5a31,0x21b2b206c9c2040364640d8f908817f90d8986c0cad119f3204de0805fe5ec4092318850878d8d9be0d8b846c4c17c1aff06340e10b7c134c21aff06a19f30d8792085087c6c2c03b606c1dff546c0c3fe35fe486340601db0886bfc1a235f61af71ff552033e281]) (by decide+kernel)
def stopd8_9:=stops 64 [0xfe21e36f90bbf84389fcb30f30431e320953e7d489f9e41096683c8212c52d0436685fb3f9488fc55cbe44a2cfc59e8fec9d3d7d5cf16762ce427981643c820852de27f0f547ecdd0ee52cd510f52ccd1b2d03f505649a2a0abebf217dc7f0e54fda1bec0add37883a4a3fd710da7d0e54dda284571ccdc32e6ae1ca5b8068d7,0x627f2c79b7b6fcc35f09567ec2a8bfa5fc254f36f39b460f1]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1026 1723 [0x6d8c08a20416f987f84b06d7c508aaa1028c66a7397816b84208c1bc40b5c36b6f619cd566cf1b570da984097b06f108c1b4b0365606c8c2739f389f7ce306d3c0d9381b1f03acc48369e0d436461041b1b246c2c6b3579a00b0d93782436960d4368e06d0c367e4363e1b3b0d9b921b17246c1c6b35798d9986cbc390087c6f,0x85c0dc986e3c81b8b0dc393662cf08030dc18a2436fe0217247e71b530d97a131203d609ab21101006e751980dbf81b7716fb79a281356060b11b5f60dbd81b77021a36e60085c244815808a40ff640368842444222406807fb2c6246f11b6f0db38631237836d61b630daf8118cf46dbc67e36d64478842104b0b46d9c012f8,0xa7215a382e37be1dc40ded9237ae1bd301516041b3b0460de786f2c3b8de38424b669b34068e1a010f81706cdc811bc300ddf86eedec4376e1bb314e86e9c030b84030586ebc042e1bab141b5708d999d311dff3a7cc06e9c36feb791f6b3473d6a91951ba30dcf8085cb9c0b660dcd86e5ccf0182c36fe114480f585eb540,0x8aaa0408848a57968894af68cc71408421b40a110bf4237de1404918d1bf309e81246102086dd1437de288f7281e0a10961b052c63bd13a0d954b0411052389415afeaaa85d14421d2d960bdc35d55404a2491882ae7a0f8837d64bc3577a1036b61b4732615cd1e62375e1bab0dc186dec37ce1be351cece6806533b917508c,0xec2d09a04b5658dfd92bd7ec25ea90460a0141b08c42017119f09611881046210bd92ccfaf621f717b114015b06bd88015b063a09e8dfb97b107e93c63a20fc3dc6fdcce02b615e081425a1a04039631212885af745786d0eb38915e224221578e8894af08c57885dd46d0af143ace84a2fdde8759c48af08c015b2f60a041bc,0xd0212051cf4ef114015b079ff6211e780b9ee1a18908bf03413a0056cef4180a12117eef0c1f7133e89c463114671c0701815969611884d976a0703c381606fec20e039d07dd1448813d1beb24918543afe554d28e8825aba40ac62d713cba81f96208e821a46ffc095eb10e01894aa437fe44ad658bc362c0feb41a195f886f,0x1de1897e3bd9e27631080f87b837fe484a0e078f7423184fec42ef05c114270]) (by decide+kernel)
def stopd8_10:=stops 64 [0x1ac0c7f56fec06ea1c2ce0c98a86693ea6404b7e059d06d0ba56f7e700879042de9901042a1748fe30a97882a20ca092a0eba2627c096f686153f60801f2de20a3f9643c8211e2de99011fefdaf8d27d6080069d2d0c182fea11fdc01584f5472c17ba3424a8a368590f20847856132032d322083a4a5fc727e195f0812aff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 1423 1796 [0xfdbc4c828f511e07a350708c8fc41fbf0b53a21f4979accf7e3bdbc8fc23f2118231f975aa687afc304ccf8fc117411b444f504be3f5818268fca0745119143e880f8cf4688707fb794f9efd2b0d0903577e5bc721b1e5044743ee0b8a09c412c61380bc64b10837dd7b10841bec96846309c5d0c613a0c1110bc2fac3f181e9,0x37bab4e1c42309310a42b51e07a35727e9948fc0a1f000978588a2deb53745ac3efc4025e0287c1a25d43fa0fdf8665e9d120cd677f6f23f110cc51e009beafc4c8bc04df1917557e0b14868aafc137ccf299ba07ac04df0ec7e64438e63ed378aa687afc137ccf1750298881a97c7eb0137d89e63f32299d58cf42b53e4c740,0x6404414ee23a074052b81038708c7501809c65399f667f53fc0e1d1ce07281cd37cd6b912b5d46a12ec31c521ae8e3c7e08d10de49750eeae4cc787f624673459a02d72539aece5e5386f1326448d1119f289aa61cae67b32a0e1c39fcd266202e1b26f320732240cf0df4e2f904f9d63aae63c76d11e697cea643bdf50f1e7b,0x6f41d726539a2c83a71829949f261e1a0891d0f4b4fd30f1647408bf0e800978588a2de65d5ac3efc4190012f0117e041c8264747f55f8117604557e0b590d155f845d99e7ae81eb022ec641d8fe8e680fca71e8d41c7459481590ca8f109464d009392a745114451d1060b284a27e28a2288a3a4bc42441cf726454e126ae2,0x10c8804bc204c7812f98218cc747f081f57e2645e040f8c88aafc168be61a2abf081f33c13740f58103e0c660ec7f941f44e3d1a8c666731d0c88446463cd30487301272a70451d04334c4c827e28a3a4bc4de649a4fc56430e539ecc410bc3b82498e9a0438ea25995cd02178633d28c7501a1dcd6664230438b28ca3220451,0x10250c0a9e4375e6d120420e41930d14105e67a15f5e4f6d020bcd188451990a812115af450a54e0710221dc895c231081cb722f66bd3e4a096868915abfb4e3ec036b027682247434501b58cda857d601b596312042f0ee2f4d14cc4411d10ea9ba62085e7713e7ec04c64e130f116cc74098f0e800978588a2de65d5ac3efc,0x5d08049ca9d214d07b3c82ac401313fa7c89460e40fe65a241982bab29c41229cb44252c2510a436f15c493408fe1c4094b019cca661bac13b448a0885b33b9868da06d6115f58279b4036b34620c99281c380e3e0db500e3e3794cfb10070394407b4fd3d61e13e4c0456a29c4a071084238c09430944290dbc571e4d023f87,0x450de5bcc74d2106fc8392822027dc0797891027dc1b37e42305018890d94602629d7cfd99055f309310464b08cccbaf983b84607045340909dcc1]) (by decide+kernel)
def stopd8_11:=stops 64 [0x3bbc00399fbc0019afbc00118f000c6fed88325fa008dd3fbfbce6484da1fd43003772c79b7bafc799ffc5fdb0e8b23c7df5a2753c8589fd43002f71079b7bc10172c8fbeb43763fc43c6defef21921ce87f00ddcb266043a786483094c838848bf806ee598f17fb24cbdc1172a3fb06daa18ff57f68061e60862660234c8ffd,0x46043b092800c6eed88325ea008dd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 1308 1590 [0x70c878a5b158f65a3f59a9563a86f7f47b1c095b83cee1db316f5723c4208cb70424a7571063bc2286f3df257a881ec36b1ebf0f5381112e029e041ebb6b1eb70f518118fb0f598014f7b19e21eaf0f558d60913ab286f1047407a9dec1e97087503ec447f2fd890ff2c1e93063a201ea37b109074edec24d5ca3109074dd957,0x877591e086edc4729c591e210c99b5804060d1edf0ce478ae211ca0101858efd8a20477fc3a7a3826960908895dfdbd5c41edb0f6795c43bee1d457cffa80c185820f88410e8ef5b580c1906c446a7511d01e84d11c2dc58c93877cc3bac768056d8465b892f1edb0f6b94788f6986dc69c77bc3a9e571da03511ecf3387a1d4,0x6d933d0e8f8588fc1123a1bac408db47e21f0712f07bcd5f88744863f172c1207c0c3dfe07bec37f6678f7b87bcc0e119d19e3fd1eef0283e98f2d1d67027a383e1246201430ae5a3ac604f4706c06827a3dde411e3d8e0f8e82081eeb087b9c3d46484781c8705d6e95388f6f95c0640d6d0eab8b62b1ee3031fed650458f01,0x747c9c5114483ad0fe5bca08ea43e46100978458f8db5c783ffb10b1e0f0eb7907f8e1badc4504a21080642dafd88101f1303866012dd69183e3e01f1700f87b5968e17bd9df8b1f070247823a3e36d63e2e46b040eb59d1c2b15f8b08c1efb33e58023608c7758e1383105023e261f0f6b55f846d99e0f8381ef74bc5755f84,0x460f9f81ea708968e21bdff60f9b810f97b58dff90b822d1f3b23d1f2b03e0651e5183c3ef7c1d7b3a7a387ef6738f0d8746decf480410e8f91b5fbe318226dc458f0b875ddac644c7a3876b63e6e46b01075cce9e887508fdfa368592f10eeb1ffebaa10025e11623e661f2f09df96f1f2b03e3625e2b882025e4beba883f94,0x483c03e3e9e1eb7247d1c3c5675d8e4990e53840a35a1ee70f698a1bc1e27083b0e74741c391e97100a7810cf01f5303e9e051a022445c788c3bac740c39160171268c1f4b03e8e044bd9ad1a0f598a2521f43243cb44389e12462010f0ae5a3b060476389607cec0f7187b2c1e38062884868e941c470096a45108100f99b59,0x224df8c60faf81f5709f62389008d858f1d8741d130e5792571eeb00f5781078dc5f0763cea0743cec728c39366f808799e12f07d0dac11f6b45951f6707b7c7d8c021e1f5f0078fa987aec91f4b0f199d1d0b0e4f83e210e7f8050c8067dac7b5c222097887aacbbfb783c5e7fc1d8b3a80725c7a0a3d63c3fdf8fadade3eae,0xff1cc70e618737c3f46019f144af1f3f0f8f840d9bc450fcf87e6c850fcb87e4c852111d088fc787e2c3f0e1f8303efe1f7b1ac10156c1a2296d00ab60792cce397e37890170d07ddc91f737b07dbc1bd73a270791c20ecd9d1d1f0e5d9bf1200fc6307d8c0fad8484673a011b08790c3bac746c396ef60f1f8765c0e8b872cc,0xf161ec3023eee0796c5f1cd70e699bebd9a80cf87e9c1a9208fe79be03f9607e1c50795c2399e0497db9ce538b1edf0033e07f1c843f86d624bcf7c4433cd4ea08f6d86f8fd787eac8d1fbf0fc182dc58fdd8794dac732c901fb703f66110f8fd387ebc3f56d603b6e8eadf1fa706b3a50fbf87dec3d7e01db1d1d47dcc0f279,0x1fd703fa6141e3f961fa76b07e3c3]) (by decide+kernel)
def stopd8_12:=stops 64 [0x2f9607dc06ee1de9f86395f00d9d33011a540c09dd42000e15fca2c7e5da1fc01a6defef817f7f7801c29fdd145870b3f2f942ed348c48e914200e08e70753469d44b8369a39c0ae51a0fb46d14889790f21444c8093417f01c1b795ca07d9a4fefef817f7f7805c03851fc036d4cc04d984b2693e883a4a4fe395b800cc8fd7,0x264049a177205f43bd9b863b57]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 1243 1849 [0x1114488812d25a578f438da465a3fce15e3fc618c45108a246315c363d0e2af62bc1fdf0ad148659c60fed810eee84620d420c1fdb04620430443bb46211c67968ed190b31e7a124d75846211c45a3b3ecd2a07657583a463fc39afd46788e0feb923f6e1f9f0fcdb9c11e6367df39ca7041fd3247ecc3f2e1f93002361e5f64,0xa9088f520b6b0222884255cd28ab29ee8e16d68fc36ae5041101381022591ed5de5184046f62ba8fc0802d2c2304801c24f71020848fff95cb88053c50808c0ad022201f10018484b08c15784622d200b100d80800d2c20177b90098803c1005bd8400e20037b15d16cb07ffc8035b03ff6f71ff70ff9921fef023fd64292bd2,0x8e88b4424fb1102784820bf77ab87b8235c147a10259006b60811c8e3a1a40864827806b6406ac12027006b62588686d252d8968407e4084076427a425044901b814bdc51c0d6d1f86e58462080dc022124b779ed086c108bf4318874a8778406615a290cb28c202f04b3dc4101584b501ad815fd821a2477942fc4142ae025,0x42208309096539eb192e1b2bf08cb423081fc40f69623dc81dc1184086f62b95554081cd2c206f7b90358819c8818c8205f208c4096a416ee44e8a208c34492e40b6205710298f714b57b42ddd1f86e58c622968248cb4a5a2014513bca1027815c4b480ac2658ffb87fcc0e6e0410517eef10356405e480e6e259ee8e201cdc,0x7e0826c412614af45a21080822c417696105bbd8ae8b44f482cc415e25c230822c4106109201f4b4882ac220a70810414701e8b220971047852bd168222899652d20a30af209f2462b8203d160d92fec45108a2658460904d8825c7a3fbef610498823c2088207f7dee118ac822c24f704408840fff958410e453dd022201f14,0xd3dca20410920fb2b083dc5112f110798a2441a0ae090778579075920b4822c40060d0dfb0839c41c60debd835f25c230832c851420df57cf417eacb20db0106b8a30834c0847f0da20cf169b88a3a514b46a12ec23110678c713dc71d0d20cb2518e4b4293d28c5743f9420b7089708c208704bf62408882dc1063bdc830c41,0x55a427a8e0d1e5737821b0494114ffcbf7202708845c2436422615e421e28c1406ce5121bc210b0c6220ef105587fbc10838a3083ac414e1feb046090458f70440884107d9582204a10118a21010798800c12c842c318241de006ac41461fe710838631107580233104f87f8c2014f10858841c20840cac83fc40460de09410,0xb5d03b9844897eef4ad04246128807730ae2f71100ee60211f168283789146b828111c068f108d8b4352bd13c068f2]) (by decide+kernel)
def stopd8_13:=stops 64 [0x8aa7f749f805be227e99010e6aff68a1fba41854d1fe225e43c8210eed0a3504bd312eefce01773c8217f4c80b02ee77604bc3f946b04bdbb806ce9980b037728d412f349fdd557747f47b70ef5dc31d57889790f208418d42f940fb454b3de0105d5d547f808fe8efddfe0077a7ed063abf891d2285dcf20880831a3fc028f7,0x2ad1f402de99011]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1344 2121 [0x24ce65b543884a632951008cc5353f4d071201cb4ac495f607288a728280d144965525995f539ca2104b86c3796a04070e08b541cc48759b403d319678c60969267a0601e9874a8acb10b403d308a2288a2441fb123368072e32cf1251d0d2d00e5c21090d2968a67a0601cb874a7acb4e7d40e5f14c43a5a243512cbe7a2c89,0x403818962f7c888c8038181479a0d8a37a4a35c140994032d8c8a2ccb6c66904f0196c81569285347065b4b378686c490b687ff3ef9121cc4a420720e4a2436081d9c48abc379b77c01ab64a718c970d8137a9308cb4a24361bc01ab00d5b5e1c9a666a9b7208473279ebc3894035618cf78465a28f72035674ca22d28280c4a,0xfcd1dbaaa411b413132198890e00d580d9a9acca7be51094b501d070559a6d6a21d0af28a9ca68481c34aa4f303fb11682045a08a64ca40889da2a7ec401e9919f5962433f70e2901e99169262289043122849e6d03972cb3d08488e284cda0a61ba601cbbd865d4a6265127cea072f8262499895ae81c0c2244bf77a568c894,0x955cc81afba408a64cc80a84dcd5942a0b19810d52b675f320aa41d424d5cece5c053c655e4a0d7cc82a8026097b884a408a62cff660ac106856cc084afb15c8f9ab122286cbcd1e90d5f72881042485aab321188420d979fccc4255d7cec66435487a9ce00d5b22bc6325c361bd2262009bc5a2501bcd88137801ab5a2a982,0x2070394421dd3b4f58714d13129c3791022d5698fb3208ae210b2d3ded396285e2b44581a79120143a8cd4359459054c372504571168b44ea51d0d2d3d94e5890eba145fbbc45710344a4fd888f8bd53940e0abcfb129c151f28d381cb448f8bc457565389c9e899f6245a11f2894f90547c445e28a3a5a249a23e283abc94e2,0x8a5796887be52bd632d0452d5ec46988123e3dd08b12d3599eec988907128225a2988a28733c86b28098b368120e4844bfd82ad163903b9869698cc1324e5890914647c3f9a1d748045792fca7351c8f8bd539431999cc1564992628129c547c52a7483799cccb448f8a0eaca73b982791128c8fa32b22c822070e1909e74e5a,0x5109681cd024fc31894bb7e33cccbc8264e504a218c42b92e53205421085ecd714fd991006ac0b233c9732af2299381f82504423d35ca2b0d127b83ec4272ad14ca25c09c32ac41a24f453122d1578943304af2d11295e318035628916a28904857829093917]) (by decide+kernel)
def stopd8_14:=stops 64 [0x5f7800231d0c6fe2940081a3efb6921fc01e6deebf1e67ff0d2345fa790b13f803083478fb7b820bed1fdfce00a3777efb469153c3fb06006de5133770874f05fc865837e69beda3a6470d1104a641c4249fd836f50dddfceff700dbd3377a06046825cfbeb8090d06ba1b747f82d0dddfbc3ccd236d8fe67e84ca0830468ffd,0x8761260c6de29400836d7800733f780033]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1479 2236 [0x870d70502224c474c025b1496897147025b228e9441910899a8281355fb2c018308950070454d1ae012d81127b4ae09945096a91150962041095664a097951095714226ae1d08410e16d54fb82298a7fddf7c869e8b463febdc57046f9cc2586968a7fe5fbe4496fb1073b91c104e64d45100881589ae906e790a19c11a4f957,0xcc484b56e94484393100446560820d0f4ccba82ba0088caf207119040a41685b880eac382641651bc9328699446333d98044646b2749e2664d753057c9b555ae011191ca5a7b82acd02231b5525e31884d64c482bab0ca3120453751d356083bca315260fb15c4272acd70e1b64a1a082312aca257133ec4504102ae25084643,0x61f8138ccd1cc9aa8ae5fae9410477884084ab04484222517eef04489594561a24f70401679581678a203a28289664e4d12e8e01678451d288d8a944e55822968697e01679a30080c51891a0acd7a93f5427dd22fc4344a0bf77ea6ac3dd2030dc7193f325ea12c7412825114419560dae2dd71211c42f8ab06d71a339462cce,0x42b3a80979007ce2d288a2436583f89090245100f9c221d2d96252e029e332f21a13e4022309c623dc12ffb10944714b420ac453975974be09b959704f1825f04693b5097944b2f8a62c86969e890411434a2f61a6ac630413ca8280088c834a226ac4bd88dc892cf51310667b8c63be96624f704b75c115e7b8859569e3108,0x55232067ef34ef19629fb865f8630ab2ad00fb8197e0d19ca30573a9441b673122b97ebbec142ba01e7d69445132cdf7403cf8b63f295ad4a31218c43a3bcc8ad4844b0a81304832dc518ace624258ea11032dc084811095baa0ad2b432cc1a021d7bda2ae31fab432cd63396edd77bc63ecfd66214bf703e709442916fb4571,0xe413dd92fab92689baa2d43ee66996ff82040214d4988acbf41a82f890ffa9752fdde5dcc3e46b549e9c35108343dcbfcbbf2ffab88be29fbbaa2543f7334cb013df4811ac081043822562689096903a525c423fb39f93dc105690092f136d662425fb15a9140e2ae19d61fd45afb2ce608115a28104098a58460bfcfd667a71,0x679bc046b20e1dd0e9f3104046b086f412fd823a24b80a781732ee5366506ce6118ad671754c2a9c1577c48e0cf1146242299a6082b29efa09c56f31212c632e6717d4c3a9c3511c48029c5049344c112b067a09c57731212c142729a5684a6d6bfa809ee2f661e4695486255d9c5538ea3bbf809ee0447301962141e6e4bfbf,0x1140e9079188e612f6e62112db71021cc0853028d595625a24238a459809ee64dd39684d048e76e0daececce5e438708533fe49873b9b1cd5b2ccb51c214c09eec9a1ccedccb184e53b4d57a80cfac8a8267959cfcc214d933ff998b50fcb0347520e087102]) (by decide+kernel)
def stopd8_15:=stops 64 [0x49f229e800afa969a1b84020e7209350cfd7f7fb14f2fe58f36ffc9ffc5fc744fd08358824d433f5fdfec53cff10afa9ec2e4be88083787dbdb7c7f7f708390814f4041964c7c69d5d323008693dd3f800836ee29e82cc787fc20c1263eee8963f8fdade2be9d8d25a58095a6a34879a1fc225839978669f898e8f3803410fef,0x10e860a7edc62d3c041d252fe393f0c10697c9348019fa7708830ff083209f400a7a3]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 876 2282 [0x9cb94568029e0045c73848ae7490cc473241312078278b9808b8014f0212299d242f12cc902c480e09e36608244f2b242b7384e12e48c69777c10912d2c909c48be06798248b6245712298913c489645f244712218906c0993cd594cc240311ff88fac9e55bf56d57e6d3304f747cf26655543e5ba0940853120d917ed32e941,0xc2f4c07e8923c419dd1247301a18eb39237b59a196fecb7ab8848c6048b423e020943495aa39e23d246b7b94245f2289fb2cc24676b866553c3496a9e99b510035629688f4cca8963108470d266a8467d7dcf40493cac10841a4d572ba819d5561675af9a15346a52df4c2311e99d50de1b0045c33c245b3a486e21986f03f89,0xe82c8fcf52247f2347501eb51f823d1d5ac312c70589147501886304247b3b6f1080f9237a3c2312c6338a41f0e3ca73c44bc673d00f871e21342de06bd37bf2decf7423c7dc11d65050bd886dede218478a08c14505084b742bd8905a595c4b70d23019cc2708c670e3c91dc3b41a4657104fc2f4ccf1d67091dc80c8f344f,0x805c23114370923ce8909f60a298e08a082e3a0fb12638a4079239bdca310284204118ce01e18c621dd0b12347504621dfd8874922c188fe3a8e782745ac51ea8f0c40b82074921c292304a123d93bec44e228cb7114119c921c3e87e3c5cb18c750188a2247f07f8465b88588e5109d62108c4268efb35a0449061d18c0c8fd,0x8483dc929c1189f8a28e8a24a309f881b394e3118220d7ec4208c5ad2f622711c60ba2728c7423051463a4946051c6085dd9d0f24970bb0c2eec0b7c2310493e744926dec5aca0dbca9d0ff7e02e511ea41f06de3b1e51884402e3188925c31e048ee480924c0e94141188049c04e3811d494451090460b818890271c288f282,0x1255]) (by decide+kernel)
def stopd8_16:=stops 64 [0x16f4c808c5d2d643748fe0096577b5703c8209650c2c3f802596cedce8616d93fb8421d2594fcef45aa8fea1002ee79040e1a37287f00d9b3b8421d1c347ea1002fe208457b34f0fe01b78221161a7b64fee08451fa84001828eb22d4c381825fe870216a2bfbfd9e5fdfec421444c8093417f00182dbcbfc809b37f70182bf,0x45fd830032f4cc04afdc5c63d60c00cbd3288741363e3f608]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 772 2347 [0x81425de87503a7a088501eb5ce02540ee5208c47a0e883291c74f41102207ac41b74caf43f911acf704cba08203e98360845e95083477797e082cf7407d37b8212383e999e3ace1fdc42f07d307a2811978902934a2180267ba07d30228222f5235e4142e82846778463a0099414ca2f7024d1368cc9ee12689823d0e241ef90,0x6b3d328d60874a31d282981da310824ca22be5321ef890462286e644230d120836e98e0b10221d0ca4c778c408269d105308c24ca65127e8201f4d9453dd1267ad19941ef929958c94ca6411ef939c42bca332221226e4f7024d93106dd08c41b08c09d70a41010bf1de068d31408c62471013ae19e3a20da46310bdc1213ec4,0x8c612623dd08420cc8461a68420433d5398726518e9264f907d9911ee84210664a6512f0c49e8263189120f7cac6126836ec4621df6060fb10ee442965164421df606852c148142f1114745650850194a778c7413014ca224cf523320499a6519912263bfb03821dca23dc8218c9798c41a50131df66b3d10210803f621081f6,0x28c9743a21c4525c2fea3013043bbb8992ccc66a3308c40093847ba1084199f6213f421083319a9cd01a28b253d328c7413014c37]) (by decide+kernel)
def stopd8_17:=stops 64 [0xe01bb9663c28dfc4e52d365bed843fb06006de59bf946cbdd35afa34706991fd836f50dddfceff700dbcb31e2ff0499b1f77688a481375a059bf82d0ddcaed03cdb2df6ba1fd33015c6156b64fa77a889a9fbd7b04509fbd780408147594b5b42c8790423c4288990126840934489891d27ec11fbc02ff112f27e79041384cff,0x909fdfc]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1127 2392 [0x451d2d0c870e499acd14973264c8629805be58c274675fbe4ca32e93cca217b10ee233e0711313be21b18c97054c10d870141c7738c6fc045c1c6786f32ee4d3270402fec41bc42283ec77c23045f912fccf8e81a608420da042106c4a3b94d789097e0881288cfa0773ec4bd881591178208099f1d12462108e544b821740bf,0x286c77c927a993ccd6677316474095702d9e3af22ef2fccba84310464bf7095727741b072e8903ef85c4805ac82f4099101f7c67d3a0a6207ac1f7c9dc10dba518907193279fb9941c740e675e553336997402df06c77030b2044088e1c5de5f995ef91d34018592b89ee0a3a25c5e228e96805be74c309c0b7c084210844ba1,0xa310526086325c2d313ccc1010e1b1dc119f519accc022f7b100326f4c8661ca6a7c996ccd6680d0e872887529cc0193643ac828c2a0ba743384c388cbb925cb66773459a4cc019364a651437813e41019323608ee21024b8a04a4bc0e8019301d19f0d3a4dd21987330c01932770436084eeb4645cca07108106d06c5915e22,0x9860ba390343799fa091195b5dceb343799fa09115510a2868bdccbf3d7787ef9109106a030125e90881487d9911cf444c2a0cae08a099f62c9ea25e1a29e8eb1743759fa0231e834c30eef0d7399ea3939949ef0cfdc1ce6118ee435ce653d28c0e871a23eba1284e70d55c100c1d748390c2046a384e08271555d018caccb4,0x23592cc18799ea270f708c593d11ee841e501a12204123da2fdde1fb8c620089c42cd02183ec4011384f78798038e450432be40d40e2320814adc85b880e21c1325325182eb3a39d3ceae68f6330089d2ad43434c04344f4e7eb30088cd9544b748089c2394b4f704d0a668b655779d2cd00a58402271411df8cd5d631e66844,0x84189821a0c987ef0333d68c44b80a78cebc8390089c1bdf66088f704c9301620325eff30058c0b1d9095f66758e44ce2e8fb3f43e09675e53a18a7b9fa1e097b1f66518e83fcc120ab5190330420ca31200227107341a02987ee3ae167ec78241a]) (by decide+kernel)
def stopd8_18:=stops 64 [0xe802079042fe083c53b8017342470001528e0548cfa3437a879132020a94065a646c96ce3f8e9a0fdade2be9d9b25b287f10764a60dbc41d252095a6a4fe112c1ccbc334fc4c74d9c230636f14a0041b68e4fc325f7f38060dbc220c425b40b76c96c61fc0166df393fb06163cdbff27ff11627f10c1800c10f1b7875a486cf7,0x825ee1f7d701193a0f2085fc1115ae]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 1227 2428 [0xb7c1e4b5a317b10bd8a5e4a20d6ef4ae509c0c04dee1dc9eac625ec11dcf7d9ef94111c749c0c83f71654667a2c420447b2f3963a4df61094620d28aeb2a33005ac2c3fe5e72c420437410a5e42317b09bfc136d89a7c3a8d4135f8335864a219e4df646b09bdce84de60fdc593d68c40b25a509afc89bcc04dae0fdf25a5188,0xdfd9ef82263b002a638c74422717131b841cf045184e26270701881f66b26330460889c4c89bfc183d380f112383d399e4dfe40541ace4c5e59997f80f4e41e91dcfcc2f81387844e1675de4e0e13a0188228696a1d262b17e7aef41f488420f7f6226271ebc622623169c61b18c47b937189a8c504340c772118842042e9ac9,0x26ef135d8326b703d381d6f96a383d39d271f2b49cac19a89bbc8167264b2acc07a7447503c04f73a1184e4e2723058b89c1c4e3e749bac4d660c9abc5a8e162e1271f1a137589afc1938d840b170080cf8059c991caf302c5d12540f810a6741dbc08202cf1378a44d5604424c862701dbc50d74a309a9c04c7e225abbec451,0x9467be1b98c964ce611442027176b266f0bd891ac499ac7ad18809c5decd6062266716b4620408740444cc63d0d4210bdc74d62265f003de0d0273f215657e6e7ec749b2c50de2273b4b9c613638a44157622a946136180996c443574104e660c9c9c525d467cf2fcf19e1397b5939189cdc50dea730409ccc4e5e44e2644e3e,0xc3a5a949f881ab0110c24411274f0ae7ad8f4fc110c062248f1580886274713af84a5a9d16b0ca13ad806de25a11e4eae10abbf427a20561b6f4504113a9823c4484fc31cccf274f0ae7ad349d2d1e0818e6473d11221591e063989d1c4e861f624599ebc624799ec4620d94624cc6312e60a2893667a919ef942737024f99e,0x3d589e9c5a13d189e7c69b882b89e6c3a3686a12efd98e21d041263884f2e09e4c4f1e09e2c204081b6816e647278703a2b9e143f13c1a3ed1124ec644efe277b13bb8573c4ee6276f47a274b016e6276b13b3842310093807ef2352bbfb781ab3508049c03f7811d48a349d8ddfa56186a482bb7a282089d4c11e224093f011,0x4b4056315e58a178ad11604f8e45050eed350d65113e1834a5a02ca30767a94743415e58914110b527e22bab29c493df8f44a27e28a3a5a84fc457565388ac622d0110caf0ff2d1385a0657845114344861189168165e108104e7121a52d010c2cbd1fcb049f80f462d0d4a4fc1e8c06ac403d184893dd89edc4f6627af02041,0x6dd20e2f0815a27104a24274306250a93f03e30aeacd04fc0f8d694744ac42894468dba407c604425589]) (by decide+kernel)
def stopd8_19:=stops 64 [0xfa215453fbada7e1d68fef213f806ee59820a32d2fe7c29ff85fde020ed67ef011c6122526fea1801bbc467e598217fd60975fa09bb53fa5aa7e1e7593fbc00399fbc0019afbc00118f000c6fed885c5fa00f353fbafc799ffcb882fb3c8583fee1e5de20bf5010e9e17f6c4337131f7d6907d320e2124fe014093377097b8fd,0x6cb18216c24c0af6286006ff115fd60b95]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1092 2513 [0x756ba02e4c78d4f732c230d3d4011aefede212ac50093903ff843577f6f15c49f2c688049c81ffc08a3a0ab11055dfdbc9f2cac52751414195648afe4060c0941282505087b55585598b4448f78ab10f0ab31a338adc40ab31eb5563b15cf5b0d3b04e5a31e851b6e834ec1ef50088c0ac779104adedea3c10927cb2b108c1ca,0x9f13b394b88053c08e727d704fa60a845102b286f1d08c273dca08c436f1044f9e965b881f51e193610d19edc0c9b2bee2a51024f8e127b9b6090dbc74a13e7856a42258214b1080c8f093e18487f8ae9adc0c8f2426712884f6b512b04adb7cb1478902050eab428bd2c02356f5647825b6ebde2223d0a11e55569231085c98,0xfac13f185582e2288a1393d789e2c150a1102f3c5f0f09eacec9dfc4eee6f85e7849604fee105713f983d13f782f3c4fd6564fbe6f93eb813dc5f27a713bda3c10279b1ec4a80a3dfdbdff13d277308050fd1e1fefc9f9d6f27e32b2fa27db00cf89f4c10a67fdd93b7827831c6093d189dac805c10c613ef827db2562114127,0x3ca5a50165e9a092f1d81a66086a8624755650451cd6eec28131407ad0a02c1ea4627e5112e081403bd8225196e3af1050064028f2f67b70d0150889ffc99c232dd2313f44ff64ce918846dc5df08c015b081134600ad8f42309c9eec4f2e4089033fd84fde09f9c2ac17be8a2284e4f6e2793208c2727b313c7811200a77b09,0xa1780406056275fa029189f888a06cb5e1f84613fb114496e32edca04c500e280324027602cfc08ac49ac51ec0306af80cd84059f8b7f62f442b01830e85036127ff00c1924ff6416e208908e200cd8a03c37d056b8d19c7682b5d2f288178e8ac51dd6eeedd780336b737d14bc675618867e4600ad8b728171e869984735e3,0x96121df67896bedcd28477a518ce20bb6820a10c501e179e94622594afd0220a0fc5076111ee9195fa4282837141985e67cf7056b0d0da8631025188f5a317b11ed46204dfa5ed4600ad81282f08b718c282b14015b20a08dec1437ca09c2015b6b4286dca07c51211e5dbe5ba2823140fa230056c11884a7a24b2836e3198e9,0x509e28431413920157017561d158a3f80157081102eacbd2a114416e50ae283f5bba506e2a12285708056ce8db940f8a12c5121df679a5006450a62847211283b4bd33dbba50660a14d6e2015b3a812d7942790ce505f2f46dbfa50]) (by decide+kernel)
def stopd8_20:=stops 64 [0x757e82b774fe016f4c8088e57fb750fdd21c5b98fe632913fb711fd82003195bdbd413118c824fe913f3c8212dd1bcc37881e410afe80090a96de2db47f489f801874b6b16d2021010c3a7fec87c69fca4d4bfbc00399fba0cb7c03a66ed823062ffac417e8028f405ba7f01119fce4fee99fa86003cdfff27ff13f887558fbf,0xfef213fa44ccffc27f48099f9c4245fc03772cdfc25c2]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 1058 2582 [0xb7d2f423338e1edc5edf36d42ed1eeead3501db149741cf0595ee238c137892881b70063d2e81df0595ee04e51081080890b7e8c77cc98cd19cd230de7b910814228ef8df048676f118bd9e8462299962025e48722d780a60af4066c9dfe7cf7e2119ddb50465ba46213d40bc10066c1b928cc71d4ad08115bfa1192f29195fa,0x3cb8336e2499a20f2ee72b98908a593d01e5cb9553f38c4080a04516f5188140336b740473319d4600ad8322a230dedf8542102a6426514c609bc485bac633d26fc2339fd8c9929ab7f8ce711c678e9cba4f2318b8d437a10fc4c21997cedd27605a38742f8903c522c3b6fa590b470094b732196fe5642d1c1edcd3113756ba,0x233206e9c105776da13fa71715f3e1b1042fc402e233e018c621083463259e8b9462038022e04370507073e1a265ca3a7a2eb18904624f65c493017194d03b9e9b0e85f2525c41d0904b2a9a64fd868ef3e3a80f58b86ca31dcf83f890280d5fb25d221cf4c92668b8843a5a066b1148fcf73f903cbccfa0695a12084069ecb8,0x89970379b2890200d5806c764232d28997362108471812fe111448a025fd68af2e47e6d63121dca67d019464b801178230410032642f63a0986cbbc6202fc530f04486c00c2c2042a25c10cbf2805be0a844bf2b27a072e3ec42e824dd34c6304bf05e08588773af3e817a17ec40a3f08c5928e99f05796241bc8463a8d42e6e,0xafa0cd02f0019b019ae41f1114372c060c154e013f08908e32c0f4154e34471ddb8154e0d94741963b439db0dbb1904739cf55d0a036ec1a3bb7036ecc9da6ae16c768731c8b3eac3ca5b0d25ca2b94b607fec9718c9712b8870045c09957914ca1b2fec10d042fc109cab97320908b2504104482bcb8884b44a71326401b1d6,0x114667cf4134667cf4e304030b18fec41b5705eb198e1b28e8a5fa1180984613fb1005be41b573f9a14c42202761419ae0]) (by decide+kernel)
def stopd8_21:=stops 64 [0x850a3c04718491d526fec1801bb9660805a0fbdb80b327f489f804b54b81004576bfdbf8fedf434ebabf849a3f7a44c48c10b2fefee092ded0aecff0f3289dc425ca3f865b3233f10157a91832f94bfbc00399fba0cb7df5e01233f6c11831bf9009d5fa00efd1393fa43ccfc9ffc5fdd081a842467eb0bf85c84eafd116f2ff,0x928152d07c6b3105d540825dbb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 1081 2609 [0x33e0cf8462382294f22fc104f6fd92e3bec1299f294b081742528e25c463114a1917e902104094426890b79f0063c9a303edc4667c04a08e88c74804dca5a59f08c427ab198f2c365122b7e84e1b59433c2339c1147497940bdf64bf6228e867c4284055d6e061783ff27192d211143616c108c96094cfa2822e71824b23f12,0x4bd82e08937e223a08c2963052ae56ca30045c3bec4505dbf03f19e14afa594a98a4fc50436528e0064c1bca37cdf8203f288a5dcbd0a95c04128e88cf8a29772b8a176df02e2c8bee878ef2df0b8b33d4b0a5cc14b78d94b583d14b382e2c52c6295f5b0a53c52860292f3adff4119f295b6394ab8a54d6c3d0844bf0292b3a,0xc10a64c531e298b14c3906e392b55d6aafee38fb0a60c3a52fe28c424a200c33f1119d7b8ae3188d7bea12ca30a2094e8f471cf44a15024688412c47a242114342a8107a233e211e814bd901a3533e50a5ec8360201178cf94975199f0270d949b9147b8a39c22401fa104614b38295b013fb0a52d6fd852661df6228f314718,0x29c314df829bb14db8230dc70a6cc535e74a6ac2534ef4514d18a67cb189142250dc70357e894f4104a2f62113945ec11d9447a8448a66c5a08a1b8e532e2825a212ad7a18e3a33f128cf4a23d4919e9467a119e9467a84823d12f62108123e3a19e802ce4118811ff47f8539461506b571c745107a5ec0f3f978ceebff8e07a,0xec52be510e94cb825829358894d1a7f41181ab1084708c46e14ef927cd096840143243fe080d99088297f22d0a60c187e7f014091ad213fa4083e0533e561823ac41f68329c30a11015714e22853b63fc29d709129d3020a73c247043fe53964088dc14ac30a6fc93e14e3922bd85376420f31c425581838e2089029b7062c04,0x952980f8530e0a89c54460a63c1cfe0212554b8d71ca93c54962a471521bd2a3f0951d82a3715198a8bc54564544e2a230224eab9542a032429f314f7b1ca87c53262a1b150b8a84c541e3d2a0b0950384832a0325de053fe29fb0253ee42b94f98a7bdee31853d629e702908401e02167fcd614f183d20a420428a66c3a2004,0x153380a98c86be6e152b8a72dec2a5f2419515927c0d2a5b24968a94c54ae4036649af]) (by decide+kernel)
def stopd8_22:=stops 64 [0xce865abfaa9a7e27aaf8b0a14d82404c9c40043c82025d0e7c0e2124fea180013774c82cc78bfc1266ee13212e9f6e150ca50e7c125c184ad08d04fb047f00112c7800733f7419afe250060bdde00d010f8e002d54fee882fd00598da7682c7c6922481ce598b0bf88d058fbdb8212351fce28152d07c6b317b0a1302d070ff7,0xf17fd04cddcabd092c120e27f04a1bbd01754fb70e85]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 1329 2660 [0xc00af9231222d960a142e58fa194978e0891d11e88a04758af1c6333f1141429020f6589142a7706b8b0e582b5c4ac0a9cc9014300a050089e94e15438aa0c54fe2a7b0a04147a088a9dc54e6488d4747a2fa70357e8854d64832a37080858427f0a76c054de3fd20854d64952984126195198a8bc4b00db24cfe54a6c81d7c1,0xaaec2155b9082ab3091fd88aabc9d89a70aa9d2c442fa7406a4a20aa5dafdca71c338e8997100a7bd88aaacbdc41553b595518483e954fb3f2a9b0eb5605f0f2a9757dff03138c4065128dc1059e180be62a9309f0f049597d3fe1888424131c42044afea01112100d00b3e3a4018551e0f7fc19e5fe95479ff0441402ae0aa2,0xa74c5a3a25bf0a8231156593b10556e0d655ae124e82a9b6b4f94e7811d121f8541188ab1c93e085566160179849394473712ad0d1388016727602c65ec2ac32016724ae9c0a87fcab4d2c515618d653960517dd420372acf07a417655964f95638ab0c555e2abf20f2aab7a091045e53a3745fd68110117d38bbbfcaabc9110,0x7c2511462b944fc8f88290645812adb16888e14f595b819161144510905630de010aadc321c85d14421d19c618c8d10a79c190e12ae53df614ed8a00ab8589015f00a048502810ab4c2050be9cab4c202164ffa13514eb8128b759fe538940167141a743189055a6106b48805f8a2282155db5802c61d87f2e851f10553ed6ec,0xccd986298ab6c3a4b2be91cd818a64ce084228682b855583622423a12af75b85558d19c4539d6e155697ab92edbb4820d2881f62b9ee1a3e11c67575ee6a165aa224538d6e1a3e302ad0555c36dbb48c6213ec5704abcccead0465b2aef24ab420177e462573dd27e048180abac055ce4719cd4a7e0481909588a08ae15718ab,0xa949fa035628401a182ae7244d70baf7b128304d0baf27e518196887448815ab894d70cc30cff621d11688344ab11d7a234330c082ba10066c55fed70abec22560cbf932c4060c2052386700c1292e2e7fb1157b97b88a2043459e020ce2120a46205c12b8842286fba2891a118233ca3bec57451d40683682af31973429d635,0xdf8571f6b5c0c4309a38963188158ab883f620d573dcac1c50a93f090b01ab4511d3f28215718489460bc97d74fc43189e249ca6b8635867fb10e88b44089561abd470a7fc18d60415729ae176e43a219ca20d28905620a7ec176e5704178c55fe25e27e1a940bc6103569f88805e3055d6488958192b0d1d3f2afb12f00d0c1,0x4b490ac8c2acac2c2158f84235dfdbc4ae4789ae18ee19e56362d2b172286eb88413804b62825a1a2456ae831dc28ac4c909f85df933d14421d25e561ec4aa7a15858405]) (by decide+kernel)
def stopd8_23:=stops 64 [0x76a842020b74fef011c636a4bbc43a6fef042c63a0af6286005eeffb10594082e50710927f50c00ddc402787deda3615fc3ad242ee3565fce32937b0009b9850a3c04718491b526fe01bbbfecb37f3cc7fd886fef0a37b11f41394b49fce32926678049dce2522fea18102ddca266e63c69e08110ca0e2124fe00fb82a058fff,0x480983fa8f010]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 1362 2761 [0x48ac96ac711021a055d84fb15e7e022038e251068ee45638a0d13ecc99fabfb10bd8ae97b120892669ab95029f6018320c1b0ba63a8af8a6f840c1b140fe4104025b4b0183054d8978891ef14078513720a7badc0a9b0cf2c7629b6b61508627897e55d478a0c4f3f7510d14f35b88189e54dd3571d8a6b8732f1670490d579,0x7a1880faf328a229e91ff62c9683ae8a73d2821fe2119158951ad3ed38d3af44ca40891f117d3a4a23d1dc88409448af201d38fb10260105800db14afab81a1a4d7f60ab8a6081261cfe834930e1a78eafe8c6214c7415c036c0abe90a11434348bd8875c4049310834a4feae25ec409400db14afab8a04812be4d9fc58e5093,0x3c48b34474a9a78b2d132ca0a697a234c427f11dfd00a18452625abd0c487c48d6a7f14a0401f5620c9fd14423e85f4e53d33acc97c44f17d3827d0356229134fa7346694ac3105ae00878a20412f524ab0fc97fd0f034435709fa092820bc8fe38624259e82f11090d0c5cb429d7ea16bc89a2b1489130fd1638ad0933f0f8,0x1e88a04559ac5ec52c579e382041eab0501cb55e431c49e88e4b437d838eaf2f19d3e81c4c80824bcbe663a5681319823d14252020b06b8b289096b5c1594480a18029307c449ae28453846245211082243d6fe00878beef33581e042b920992657c44f5c5d31d122850b10810968a7a1ad22535ab0ebe5f18cf4f445388ef73,0xf4342799453d3218fe39ca32d3d4958bbd618fe5712d7110e9681a5e57f475589476d57935fae8b21fb111f9410d289f62ba1d0401b632c9ca6abf49cb48c7441aac48d7886794623732c9ab129f097946774a4edab288036c1a6abe1f409a57f2ada311b9924c4fa8550494cd578e250477231889879f8240714b58e21a51d1,0xe0379963121056bc1bcc99e087448acbe601cfe0de604844a6bb449e19e89ae903ab850ea50085920c55d1cd36e0eae5714ff5b13d0d0ff4a13cc83ab8231d1589ffac1d5cae694f43140a1123e85f4e51d47b91403660930e7f12538891f42f0d3f0463a249353feb0fd0d3f00891f42f0d372e7f65a2b1afeb0d372ba1108c,0x5fe9af28e99115632790c0c1108b474f514119e3a2209453d2a10404f5e9e1a490bef0820820a67a27ff6076eb0bef0c62425a844f50bc113ffb03a7106ff3a83013b0b11281509ba54009d83d6a0dfe15034baf94f5d4009d9641bfdec4a57ad57c1bfcae8b4f43299106f30243f65a5f314f]) (by decide+kernel)
def stopd8_24:=stops 64 [0xffa08820e2122fe002057b8236d469614bfa404c741daafc1050b1e0238c6c499498c1bfa863fdc044481050b1e0238c6c499498c1bfa863fdc05e612ea1b7a1e09022414fefdedff38ca4dbd4300166eeb068b02408b52122c9fdd0ad9663a9c59bbba0e761179667f50c00ddcb1e6f7f8127ed1b1a0e8a131a3c1020608fff,0x144]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 1332 2803 [0xffc15fd958257ee978ce206db15857e618c12bef0038e00db057ce12b8075f88c457d60052c6fec2be30ed5f1d1695f98cfd5c74e329357e8a28e96a415f78afac194c718c273d1451d1015f38af8c638840895fd0c74251854533f5701f6211440feae510947a2083f608841a24f4f4147c1287504987a2ff4414010d831d59,0xb2682fba82b0c12f28cfae0561834d615ffadab0116b88be9c2d402760afaa6ac0b03c24a710b63739695f03cf50cbf5c0b6316895312ac135d1af00fbc5a1a28407de0c9f9a5ddb81f795c04541d6dd81f7b9ca21d85f1f465fae01f78a5a1a0615fdadab0b02c57fe10b01c1ee252f56242e5e81a8415c07d316018a26704a,0x81696228220be504174d59ae8b66abe05c6539b7cc23120609eab35c5930be033f86b3a5e33946255861b3ee72d2bf315f10f197eb81b3e2d101a134f65357ec1288a3b45f152ea4bf5c0d0f4262440616038d560b5c04a47c494f44095fb04420d127a535c115ff62ba710164ca57c43c30ad2f19f5c0c2b2b1d044135e8678,0x6bb16fd0ecb0fd685876f42c3708c7c49a4e8b0cc0fb10fbc59f1c401ef14104344ab3d97071c514421d2d0c59f8084616178b0adbf8584e0f52b0fd92e0858462c1f33858360f7d889c313f047a22100db016cc452d43caa3a05419070a858489c3ae80b8c2512058062bf7146210957fd8e960b8b04cad046204775c02e305,0xb25c58ee2c572b0cb0bd6d7d01ab02c9308e8b23c58eeaf96458ff2c871b97f964192b16b4a7fde58fe012c7b22c1f5b77eb7e163b8b1bc7f961d8b1cc58562712c6f1629abe96feac32c6b08c7c17658ce1258c65ce02764ac323e3b27f3d2c5f162d8450b15d696298b13c0bcdc2c4b0958600b18b09c9f2c471621844b06c,0xb0009d8b2dc8a0fb006cc02f2cd75a931f015702ec2cd31e94499eb1823b006cc5004ec599e2ccb0598e2cc309af2cbf142cbb5a596e2cb301e354595e2cab23939b8165380d2b014b03b114730b7e08765946b42c9f2275ea45122592edfdd96338b26c58d62c3f006d82c332b4e89242c234b4153b2c770bc13a03de15d7c0,0x2e28597e78cf4d7968384efe02ae1d96698f4b44c59ae2ca31df5045624a4b051ec16878036c3b2cdf08f7a15809d874b42c5a0e2cdf165d8066c6b013b2107a05a0604b3fc8b3ec59be013b167b8055c59e63c2a8b3bc1ef2ceb239b809f917f9673811588d6eed8a3b937e84b38c59be2cdb00ab8b27c4e02027e35bb112cd,0x4029b1441697859fd5216c5728bd8268833fa94622d2b084242d8b1d2884880632f5c4583a908c45bae229c47128c45a4e03c56018b412ca6bd3968e94622d2313fa5614eae25104606d191f10520036c206aca7351c8f8bca73d1d0d2211884d0d729d0244416898b3ec25a3e2d1b16638b30c919e89f89467a16858b38c25a,0x49f804f61d25e50d4a4fc09ec06ac4804f61128912e23805361d19cb4cc904f00a6c80d5a14415]) (by decide+kernel)
def stopd8_25:=stops 64 [0x883a3fdca421b2fe126c48098f010feb1b076b028587184994982e2a14089b0b2b04ad9a99898c14377171048d0b297f08963edc73770cd5dfce126dddfce901307f51e020ed6482eefe738dddfcf49bbbfcc23777f98c6eeff514bddfea0083777bf1cbf862be126c4809b7876afe712916f74bddfce0143777fb087f8218fb,0x7c6bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 1737 1973 [0xe23ec4209e2908416b5a9ca2450038e2d6705ac65ae53ae718cb4b56c5a762d3715f0354e16999630b57c0ac4d711d2d5b26dd2b96ab93cb54c80d5811d8a72c92d4f5b2d4b21d85a8e023b05a86742d3f17cb4ec92c9f27961d808ec06ad0853964ec08ec1e92af74e35b7c3d442f023b06fa83dda4143a05a6ef62c757ca7d,0xe8cf0073c5ac6482796c38b60c80d58929cf16bf8b5ecb184eb182096860a405450b5dc20052c5ae61069465ba014b26fc408fec119e2446310029635e8b51cbd13c49385ade122ca322c3f22d4315bf95b813bb299c2b6f86aa009ddec744081081212d3f2b42b7b200a3c2514431855e96b98a0816b78b75c23102f7d94f6,0xc9e5886029b16d7901ab2aa32b7029b096cd82dab0688d2cacb69c92da35b2d9f014d84719d5d7b9a80a6c5b3626a711a595c37899b6bc256dc0a6c680446572d970a70adb7695ae80afc2396c98178e96802962d6725015f84f406ac494e9802bf2c61384600a58050ec10d70052c208c4f125b1e2d8b1ae00e7902238040e1,0x30b7ac27cb74c4796d793ee4d5e235300cfa6badb0b79c6bb28945bc6d72ddf2b134f7c12ddb12f4595e4f2c47013d8b75c5ba61035668db804f6116cd88d3c5b9e57125b962dc708013d82725eae5b8651e2204f62d9b135588d3c26899b2bc1d6dd013d80088d8f357123b2dbf0828b6edae5b6e568b4cc73c12db30ce8b2a,0xd25c66b65c5e02e2b171382d3b05c4612e1f05f459664f2c4f011d8b7bc2ec0d58557e023b249adc46b66fcd55b7c154b86c1653808ecec0d58155f925c2e19c2a17098b83c17058489703b5c4b80c03779169b8372def203565bfe56e0dde2dd716e1924d6623572b96fdadbb2df7016f9812af821ff02def08256188dc14ac,0x3180277249725815972f95c9a4c194404ee2b8f24b92c57c11d695f5c09dc90d0415aba35e0147925cb6d712e570a2e5317259165b93cb14c051e2b7b240d5db8147925c9e23132bcd35b7c0d4a6b81478a097258631172389fc417c4ac0a3cae244b90dae25c7e145ab656e04764135d83235f0a2e3b27971b808ec5bde406a,0xd2cc36bfb0af0c3b2e8308ab81ef908e4e173f8d563189e72d0058c8230052cef973d8472d0505c464bb0052dce82e77084202e6b1af02bec5cc62e576b965f93fd179a029602bed6e8b9cc82e6f081020144c0a370b87c3b1b51a8051305bb604b6cc944d7eb463120b9ac245976458ae456fe56e2565e19a2a70152e670097,0xe76096f18a16dd8a309d1cba1c01ff8052c1a1753811731835cba8c4a860ba1c01ff8e708cb4f4111781ffbd88a086bab85d3e0ba6c1743840f7c174b8071c00a584b9ec5cee103df05a05d2605e5cae12cc700a58dc2e3f171395970181d97478293f00a5803df16ef8a16db82e8b116786309c2e871403df0038e35e33d232,0xf550029600afc5d5e2e9f08e1a00a58a6bc4708cb75cb33c58be2e0f0165393b4015fadc117718bb7c9e5db62ed70a2eab022e9b2b45ac62ed306039e39cb9bc519e166593cb16c5c162df322ecf17658bb1c5d86035601798b74975f8baec5d6e2eb304d860d11b1958299eb6f7fa85d5e0baac00a5842d4085c862e2b065c0,0x21188102228696b59148f8aca20a23e2f29c451d2d45abe00d7c6880d9a7f1035601af8a71041ae31189a7110038e00c8c52d46e0ed01ab0058c0191921365831236b2b97a665adb7606461202961402960412d671777b5cba7cac4b9cc6bcb402bf17098b7dc25dd64f2ee701ab2ad70057e4db84d8e0c48d9cafdf4ccd5b7b,0x35c2c6c33cbc1c518907c4ac2c6cae840d33f8462291f0b5acac013b04617818bbfc01af8a7a1a00d98104350a7f0d70a05c06be5798ea6cfe021ae25394b448f8bc40d5816af8035f177d8416b82a728c4920ac5028036c204918acaf894d728a9c2efb2b2be25134647cd7044b4509baea9c474b4af977b8bbcc20ff2d2306,0xbae057aca76c93fc4175c023ec986b6f7ca8895d248c2a10bd96fd88a094400a5b5d2335caf978d914014b2b3d23ebd888fab9e978b801c72045119ae7a0855d8b4443d1ae055d8bbdc5de6570ff2e47066b88ad619ee38c12d566ab892f03075f400e38bc4c17878d70c335a5e0e2d5b169d8357ac30cc6978595cf4bbfc1bb,0x8b5d2288445ec4f128b4120e3abcb05d76b8b2d2ef708085e46481494ed86dc175caf2c415af05d70cf0bc7dacb4bbcc90405d7239e9a6b487f966993cb19c0]) (by decide+kernel)
def stopd8_26:=stops 64 [0xefde1427106228ab29fce043af70467297123f9253d477eefef7e4836d7f6b92be917f58bbbfd843fdff496c5fdc7fd2414e9fdefc36d7fe4092f8769fe48e26fd84ffa0829d3fbf792a48703204e028385fe4525ee09bfd3f87697f88e20a5d0a657f26147fb0cf42db2fe90133f38849d2074d07ecbf849b120253f7b038ff,0x1a311388ab21f135219ca1c3a0fea076af]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 1476 2889 [0x70efb35c172c40a1f6229e86b045004fc094e2c4708c400b5901e09e859a12ca08979b8b5594653822288a2127a5e66b71427d9af4e99e8a210e9694014b08bcbcbd03a7138c450052c2102ba2d0bcac1189e08230052caca14cd2fcd02b707d70aad9087792178f81084848484081584b4e9793928231d88c5ae85808689643,0xec48c62cd9868217c9fd5af4332cae17278a225e0ae8340541811e8fb0412f3f064984945081926004ec5e765ae2064982a355c411d04349af28250bd0c08344940e5c11411005f91af0071c0ab3d132e0211893d09728929ecb979f81179d96bd24414814ac30f425c02fc02257425133184e50b5cc0893df66b896b78a22f3,0xa2cea01278a25f734fb2d8ae718bee609c621113ecb62475c4517a98bd3c5e0e44f34f5d9821d8b4fc80d5ab7043b255c557d6c43cc08762d35fae021d867cc6097a58bc1c242ffb15a2d2a08761055d080b96c51022106b91f0400cd8b95c20826b89ea565e8e044a204b92d9b3f620b5aa57d70b3724a17d5891ae199619f,0xd01ab12585401cb2c613846080a004fc086b84627892f6317af8d70502238037610e8cf2f0f2413c01bb2035624b1a97ad8bd5cb184e2027e1211c41546b75c8e616a3b58ed0551bde16e912cd2ccd16a1936e815635b10fb0103674127e01578749786a527e055e03562402af0894489711c024f0e8ce5e1648278049e406ad,0xf0674a5b8055e0093c5ece96221e2f7f5b02af12f1123de220788ba5ece055cc221eb700abc0cb1d8ab5adabc42ee86c57a1d67122bc43617bd91c2f770895e98abcc4bdcce80db812780abc5ece965edeb62216024f06c4484748bdac225ece1d962ade110b5b81278d10ab3adbb756ba01cb08e009f843a6bcbc4c94039613,0xf5b111b088908e8a080d760066c5a628be276035e1960d7601048bedd6d5a589a4f9a2f973b6e2a58abdad888b80867244156e512fb32797d780decea4bead6cbe9c8bfcbe8c5f3e0be6c25a8612f970ea69ea3349206f62f8301e5ee612f6b0abbad88898be4c9e433037b3a92f8f5b156708ee17c5bde17c3844ae4c556625,0xf49100e58633de518027e45fae100e5804fc85025f460bfbc9e9734901cb17c58f797bd9d1b7962b06b6223e110508e2135c94d2e617cf8866027e40396f785b97f58bf9c2420200dd875090bf8c5fbe18c2fdb33c2fd723882cbf4c25f9e2fcb0285229314d997cd82fc700dd926dcbe1c7bcbddce897e18165f7e2fbb4b157,0x160448c5e3e4d18ad5cbd4c5ff648944241057d51ae02778d6ae518840ab145e960fd8203360410d11733835d7b1f15942e63141075c4630036c512bf6cf36657c3430b97decf9982012d8a2044255c5080e58bfdc53bbe5fe1b04bf6c8104bfc520ae67725e0e9b962b0eb6ec15cc00e5804fc251085d0072c2009f8bfcc3ba,0xa1f55809eff60881f60a4a0fb10b128c408e82b966b85ab80b8c02205aba598058a3115f1d560a405ed8e32bba9803825946205681d018321dd74600655f0be33c6152b74325c244404ecb5c0c97179d86317b158ab88300b4317ff874b9ace995331004ec943a85a1a58a5d502204400cdbd9ae027bca426926686dc13bc2b,0x5e00cd8013b11f420c3b264f5caf980985d030ec601e9600cd8a]) (by decide+kernel)
def stopd8_27:=stops 64 [0xbf7b05fc02de1028597f7f72889fa88463ffc146f6846991e078d0010410ca3b18386a3b1a6478219427da385a64781bf4382a248a18d97f480824cf9fb8910111da3442a913fbc48312c7433291bbbac8914084051d847f7fb0cf1fd45c8a3b0902b8f4fe903b53f75f0fe901283b47f51fa28a3afa5c6a5c590273942438ff,0x40843afe5ae3f1c52f8f49f6e4c34eca8913123a458bf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 1252 3077 [0x95e5ca2b944cc61380396d5980e4ffc01cb1475018811440881d5989326b8082df311040bf702e996ab306a0a01572405fb8445114424f5d676e0a122d702d4cb9d14421d35e1bbcd214ec2d4d6e6b84627ac62271f62108e2d7120443189e2444ae90c6210c615085ecb620c6709855d71d2bf940e6594740c6708013f2b08c,0x1f2c2494b44dca87680d580f9658c27400a5841a719ae51da26a9b278e8e510d1d301af5a9c808e545cf5e62b16380fb17a1901af0af3e61c434cde76e6cf4e6225cf728802df2c6139463a84884f7d8e7313d0cdb169af408275c0cdb0e88b441a252156194101b3066d81141484080bff00cd846bca20d2890560a013b05ff,0x18c27470121c033604013b08a2509aac04ec138466b8027644c408013f2b010d799935d704027604871388148121c50442562f41077b009f900e584c8935c1dec2e8027e41ba3a0356200ef646821b4946138226ffd88019b2b1276035e2728038e10b50200276462aaca71393d148cd7004ec6988029612acf5020226802960,0xdede2288a338e871e21119d639a510391d57f4a2104bf1decf1d1c97e7aef3dca1a21023a1a045f8868910bf778204d5823a016783dc4858e040628802cf0ee5638e65fa20a4220521f666cc4194101b3056981141f6088a21090dd74182c704504cf982bc461394dd9af60fa20d728862e659544c8a80cd810013b231512b01,0xc7332d5863870e2975f65a5dea0e7d8a554a63e4a20723a7b2d2460885cb9d5ae205cb847b21565a78c42184e1d18c48de1ab915cbf5dc7045cb11451ea675a47781a11a24f7044c4a08059e578feccfd5c1173c1657a246fb15c59e020ce21208461502468810573d1228ea0341b42108f7e5bd026a3c443a1a25624250448a,0x8c40e38e9996ac746312b0978e089996ac41121198e5a51d11eabe382f1069a7ae2c016b1440e474a63cb4b18eab0ff016231890890d6ae26b8bc1128042c20ac15b84b38a33cb15935b3ff27a91b8c744fb1580b48cc86b5740bd14c80e16010dcf45534db8385847747b7c9158f5b768a31dd7123fe4fe503172d1c6228874,0x48a4ff2c12dd704a711327f10a58823a67e27a874c708cc710bba7a2bfd8209447a810]) (by decide+kernel)
def stopd8_28:=stops 64 [0x8e9a0fda7f09362460dbcf8d7f7fb9484369ff1318286ee2e29a916157f7bf1cbf864be126c48bbc03a6eeff6117f148ffa413f800816ee6da816e82ca8d839d845e99891a5fc4166f6172990212253fe62f6272cb4999988c1801bb9660828dec4e52d264fe913127e00f857f7692fdcb9fdd9c7d0077b7fc78ca2fb4d72aff,0x12049abf4c2028d247a4414ba14cafe19ebd96da7f48e99f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 1160 3109 [0x163fb1248958dd543fdc72822e5a14fb1bbaebf4a3124a46a010b2239ab04219eb3fc32318848204686e299443b04c743128cf46304f416fc1146258cd78ec9c445122119f9463a8f448412893d15e2010b4403cd84371076ad100f36128a218c2a060ea5f4504a2c70465026433d0f12c710087906643d211881288f7421083,0xc104cf2f31c4665abf433f051414ae852b18c10d12512b94421148ffdf1c414250a8a67eae09141406ac58e433419a44042c002be24c93041acc0c67ac84cd3fc3fb0dc13c820b660633d63266bb2990e4f30e638729e8820d39a830055c53884089ac6eea69fec4d5390c8908828ca0dc49aaed9bb0951d85f3d3d637353522,0x9f30f712b9484999144281005ec06acd4080938404998978ea441cbc5108017f089591cc500e5e15c1ee723dd1c9701cbc338e8652507b9c5108a25741becc895ec0e8108b5d2a711d37ea194108c10410650a801b3080d99094413f9a20a100ce3103af3f886200d7c9110ac15e9a1518cca2108a2f7562251204d1d580a97e,0x4225c208c41b89e206acee62218c274112e0725a3a209d27188a5a089004fc1ae1c100dcc086e27f2206acd66838c613a394400fb811d10927182028052c080dc45a19b9414c127fb10bd8b200a595992891456e1b94b50e7ae00a593ca6b8556e95f29f9072701ab336f23b948289a561fb10f7584565d6c40221a8e6e8bee8,0xfff5d2121228adc010b02af35608d67402d6d602ae12510461a6e2288a5a3a1bc621061188f4108c82b748c5ae150935d7b04c882adc2c4d2c594829a1029586092511447159b5b010b0875a5d2ae4ff1238c4ae150928bd888ffb1584681cabeb94e08359c74564330c4a31084088f82bf625ec401b6562bd8848a21001b60c,0xf624319ea10651088424cf57987ba00c2cb184e254212029e26acc718c273d28cf42304a235fec42721cb941280276970110447c10c25ca252310017e04ae8a13893130427d88]) (by decide+kernel)
def stopd8_29:=stops 64 [0x210d8ca27f508fee0047d2e7c7f889f882fe01bb9660811f287cfe913f00bb882cd4b9d1fc416f00ddcb30409cb6f94510591e085a24a8b9b1fed1e8a3bf6ff7bf0f95fc24d1fbd22624609112f2045fdfbcb2fe216f788ac23fed1e8b1d07cb3f0169bbb608dfdfde59bf886def0a3047cad09caff7323e9e410b0e831b4cff,0x8948fea18ff700dfc43c6f6fef]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 1235 3123 [0x62b60d60ec043c8e1f316b062ced68c50cec043c0afd42f98b183fd315f028c56dac3e18ab8be1e1ba0bc2303ca15189f9d8b2825a072cc54ced6b0f0c53c21f0c46bcc52c629638c48c51cacd4c50c627e7647c77f35e7b4210254e50bf903d6ed389454e5a26a57cc6205c14b108450df75ec41a504679477d92d2462b9427,0x4fcbc6774be032e08c63c3398c597b11bf65425a0058c2317b08c5cc8772e6fe2039611f3187062bed662a6c823aaf5501f818c380c5dc62a6316f1946bc35818b402c610c61c908e8184a8ecc56c2426296a7318316eb15c4612bac4842f1431f5317f2518a39d8087917dd00f498bd8c5dcc2556b0315717c3c3462e6316f0,0xc14e98df831bb18db80a9c636676021e45f1104c58c094586a0916d40a9c3a631615a707bb37f480a9c218d78c6ac634e04c68c9d0c67c1e17c77f35e0153a230be0ebb0c0a9d2f4ce0efe01538319b3a5f03d60a05e50227c2188b0d46e18cb9d406091754227c510ad1a5bb35e08e3117c13a019ba009c318cb8be1a18c983,0xece818061e58c2748c01bf231c7207663c60c6dce9474131df080fc01bf20c70cebb31db02512387e20bf7f02fba0ecc75c017e0420448263660da323e3bf9af104621142f94e518541ad5c6231d91f0372ff31d30831cf17c748fa2ff31cb18e38a18e18270c240f1d98b184309c30798c7874ea885e138676e81538c58c07a,0xc9d4a1fe245a28284cb0a9d28296b03f7f010f0015384561e202f99d48108418fb804036c274a18cdabe1f1208c8fa10061e1117ffb03f156948f89babfc76637e10301ebc1fba5192f2dd83d78030f00df84a2108828c7cc63de1dd7ea6afd501878633de0bc01bf0ec013f2030f201bf024208030f231cb1af0c7ac63ce0c6,0x8a38c82d1fd6bd12b754627e0c81dece78061e3ff0058c0640e29d06406d6ef9cc7fc00a590462282c1108b474f50061e28c75088413b65682c4a1a263f640216483fd5eaeb1db409db2c61502a741fe719bf8b1f66b15889083fd1e941288d62dfc043c80a9c5f15878225117c05e1a17c3fcf4455a2d0688755eacb123d05e,0x11d3d96258e83e6a1322b02340541121913b1c2f98fb8319318a7847d4a282087c62311ac120b1c4219e87c2a146446046331d17c33d0f948fa05df11ca20c87c64367600b1b9d081df28c400b19231472b75076ae548f83ec52e2129ee39ac32172b7534678e94f509bf38c4bd23e081909846296572a641e17c7f7f0c50c91,0x11883fc232d016318908036c17c4e704a279543b2864ae41f2be19298c93c80fa3594324b1923813243191fa7fa97c4734ddff3fc0f97d5a7b57664463d323b67e646e1d6ac3c4864663fc3e830c8bdec322b02c70]) (by decide+kernel)
def stopd8_30:=stops 64 [0x73770cd5dfce126dddfce91811810ec24c18ddc53751e16eeff520514009d04faf700112c7800733f7419afe26306ee11400637f6c40a37d09f2ff11402f37725d436f4626fea18ff700dfc56cb31fddbfeff79cc0e728c6c10b33fa86006ee58f37bfc9ffc43614081b12284626fef043eeb13f857b143002f77fd882c50fff,0x8963edc]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 1523 3222 [0x44a0b438feb3d48c82113288a4aa0cd615ab233980ab8594752304a7a2121ff2c3eb0055d914c3fc5cb08c740c47bac2304413cd3d0913d10b101e296110d7591f05efb540f27f3d172c128c7758647c1785f2be2e5f38211968ae84633dd6082ff664f522f8ec5cbd788232dd62b87a0b7f0582065821dd6190ff75e4120c74,0x797c759bfe1a4325f11759fb100988ed2b005f30054e24e7e8ba4bd9f7f017cc8522321e5f744820e7ad1233565f0f28858a586b05e027623e0a5b7150d75ff60267b420229802c642c231dcb6e6bacc8812c714b43a05332febc825a3a7bec4844210b3d96504500a421612fd3d54c5e90a5ac06bc2e889317b2667d451d35e,0x5ffcaab9ab45f1fca9ee73fcad6ac3f21f122ff82744afaf56fe00878d680b4c17ce74815fb03c37f43b3205a641e6897c1239c8cd247653b502d35e150be2722b5e408f377af405a6417ca39a321d2510789ea17b46203289052b4043c210c8aea090f1202d30ecbe7aac56fe016983530530f5ce232b37ff2ac40f87997d58,0xad86649d4671d132e2014f7b040e2138227ac48998f99464a82305168bc1651fe5134e6658fb137e5113a4620c88765109bf0132917f5bb27c88a00a590965081f668f44aff2fa17a22288a5a3bacf516c5cc1211f3d457c5bf8021e35a39d2056511e87f303cbe532640bdf01e8359e98ec41ef5aefe05ef8c67935a473479c,0x1a51a8991328a7c88a47c17e51fe91d86527b980b38589100bf7b10267a21f92ee98996851f0027f05b3d6cf325aa5a3a25bf1200fc6305334c49c2130d62402f305f3d6d3325ea08e890fc4a9c6309344c49c253162447a51280d5b4647c41fe6fe2ca3108a26587010f6410f24dda74d27b9cff2280f41f14cff48050609e7,0xae86601d3802831ef817cc112223dc0596f200b1b2084e3bc80506ca32b291908c97101c3a7cc6366014191a3192c11f9e0141b5327986b67121bf209ee8db8c9608928c37a1c990e0700a8c268815afca0463346b31c87013045b90059c57d502a307c3abefd7d92c56ec2226e140a11050be9c4042c086f3326b3fc3366015,0x21e5075a2399ccf3aa91d5842f08573b04be90d47dd9f5cc215ca33539b2ccbe37d26509fc94488666f39686de401630e4a7166c547790d96bb575a01630991794f90cc1d58faaa98ed1b9979b3165a873d76c38703e64359bc71545f14faa6c984790cc8e7ef96d7fea88e69b9dccff7fd2033e4656459108015b13a0e1d8e7,0x309c409fcbf37b9a114d68494f7c4df94600b18a3bc93fb17e650445b991590ea9c420407e2a72984f329982c9b98eaccc66511e60718c2701e7559b7cd08a6b424230058cdfa113d6ec9d5e600a58140223d0402c406519bf8460b7e07e00b1854f53764feb359980296137e203f01016305fc7983bc939af1ff08c42bc870e,0xd3407e869312dfca21dcd4661192e9d8b0cdf665109292f96064e009fc02c644c111002c6422d3f4c31999cc3aa398eecd1ccca27cca]) (by decide+kernel)
def stopd8_31:=stops 64 [0xd42204db08cd82d2a10172dbde0858c7415edfd430008787dbdc11097fba92fdd387eeae27fba51f4423b6a62400bb880eb476d1fddad127d0420c5a5d1a20b9484755dddac3493ebfe247f774bfbfba8410831688ea7fbfbc80eb40041035697423f87593fb8d59fefef2109d0922bf8ccaef90a2292816ab047f0050554ff7,0x422f6b18216c24a1015ef0f8]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 1013 3333 [0x4bc4fb2da2838ed1886d3d12282918e25a7a1f0a841198b2be829916d7e31198aea8f93d28c45a5189e33d68c41ed462288f463114623d08c4bd9904bd093aa57fefe23d0058c082feccdd8848075a985ff4400d795a892a92753d00c3c5006fc08945fd79bb04489bfa54e2224318541ad22087602cb6013fb25381f8ec3839,0x2413d1beb207267f90433963d0488222abdc4892f813d17f32013d077cf4128cf50467a8f514f503fb850299e081276887c3535f01fdc5192f568883fb92088252a1e55d7c48b4630528230050c718840ad5c4b1d251dac2a5a38e824ea2438c6109533f5718c4872303ea3ca24570c5a3ac604a7a383604470216abdd141282,0x8ad61e7e28476d19e5f8e07add12b44233fc7145a639c65a7a2169ea579460a42046731f211cd434b65323aafb2c2a3d1009e81c0ead1a713710e4675d6ecd3b514e1ce79411220b2118541cfb230a94c73f2a51d0d2d3d962409e8467a8a7ab1d084bd44e4344c4a1135c704b57ada31890a0fa8f122b962d1d67027a383ef6,0x7bec9087f75ec45f3122dbea2833b602164081042515aab3fc49d5618988cfe82303d6211442407c01670ff883b9a0d2cda873f80880ba7fbffecd4c35860a15ae710864dd0f661882221190afba2590cfb04e703f90104dca1a68299eb4fe4597451bced03fb113558f2a2b68a923d84103392fc74074e473689144b2647456,0xa3cd76602169fe1374ff123204b30036c904fe33cc335f744b21911ba0ff34d9e7ecc87a627f20e41754668531c80d984ffcbaffe27a9cfe090f818703c344e192363870fe870e070e838884e53d4cb66e99ccd663dfe1c0b0d118647d8e1c3dbe870e1c13a323648043c786433ec7727b933f00e2ca0c991c99f63a07038874,0x108069e13b6a1407401a799ee84b14069ef6d407ac2a04c61356473259]) (by decide+kernel)
def stopd8_32:=stops 64 [0xf58815e5fd830205b7963cdaff27e43e9f0840e8a162121fe13679b7a2c90833342c5fc26c8cd3ebdf909afe346afa94a22ba1bc90852740b4ac4000b941b103c8b10927f1079b78b485ca7dbaf43a1210362975a2eac353c4685e5427f7800733f74196f8050bbde007810f8e001774fef000a63c00419f56284057bc3e427b,0xf042c6360af2cc15b49c81ce5fd6284057b6]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 1476 3428 [0xb8da1b950fa12aac50073618c6797a00e6d6bbbfc9374486d328039b1940273e476236aaac0e6c2982698cee92fd7401cd905ae842cc43eae3c347d6a91d0f7d20efb7b072478e9b550721a2559ac441cd1bb557ee51cc47f6a91d5ec17f60e4f71d366a2cd0cc4ab35892263182d585429531ff1609090201a78a312b438712,0x2d4e944028638c420561f128d9a392aadd9533178eb5523a8a3be1514114c763a6f54113155cc4ab35f3a8f9a396aad3e56cc475ea91d0e70a8a092627c74dfa82a62af989566b05fd8698b5ca0893580286f61502b0fa0d3919a1585f2c661e3d7548eaeceab2661e6e65d97dd127794f874ac93ab9a434d53f5d2f8801cd91,0xf74808f73b5f8b4511c4afc104062047b965665948fd086304afca20967a241b108b21a0c5cd5c96b9fe8b23f2821a5a3a7bac888c09086d23855b97a2675e055b8cb3c420410029c244719e26642563d0c0ab70ecb47a8f5148b98200db20dc39ab1daf80880fb01d6d6a00db0821bb50fd0f543a8355d7c075b2c624118222,0x4afc48e8692f899940c5c7e12d024024e6247f14b716851f58844a5c5cf0124cf74ce2ba8fca0f8b8962082ce1a252b437915f908c1406ce5121b38c408205c14b17b147e3a945cc57369aa15db09e6d750b071a624561fe0a10b071411084523f09621b1211ccc5cd6d350ac747e338aeb84f5b5d42b1c68ae5bb75df7192c1,0x2368fd0a7ef1d341a0969c7ee843b840884599f5905e21ce67d3a45cc40f5843b8727bc36e94968a2288a0ac88bca67c779d070139c02f708436799744741ce0b4e9073407ac02f764c821b74a3120d82f11d0fd123a08cf0332818b341965120d88e83f4488a1a3a0c1cca062e59448afc74570f3032bf1668e890d6ae2420,0xfe58245121fc10da210ecb3d06340af3adc0c07126243fc574c1188259904a08062615b0a9312f1123de32c0f113720af1adc0a93032c762b9eb611aefedf2c51e57f90d25f0b3288581898a3a235ab890915f8174610842121a4be1e60682e8d1fcb899893462b882649802d654c02370b24d74b0d0c1082257e04c18040f58,0xeae74e415a0e9acf4a86166628c408cd15513dea310021611c60b057008dc7fa006cdec9601dda7f2811af6082602ae005ac2c93121ff2c422d0dd400d982310891f104d3108b49fe5820800af9a315c14c4a296811419620e7f298f2fd96bb8e3905ebd3282333fe774259ea590d58f68841ba05fcfc050258e21168e89c94c,0x107f9eb52814b604c49ac24edeba0296c082670453d12b3fdd05691ffac37ffd9e846227f4a9daab407a01670021e1029882bd0dff42e833fbaac7fca227fd67a1fb16437d8a9dada1e9410d031d163189090da166643a09]) (by decide+kernel)
def stopd8_33:=stops 64 [0xb7908bb34057ac408bb1468e95086cbfe250874c7f7585fd8286de2e2bf895a3fdea458b5fdefc72fe18425f1034fe91b7e250874c584002bd3bbfd845fc62f6289ff441042c4fe0040409f6f68e8c842c4a7f74206a10919fba58c10b6126057b1430008887c3658c10b6126057b143005e60b7a12fa12097f58a1015e58ffb,0x1dbc0206a1091bfbfb920af43]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 1308 2823 [0x67f81b318b22dafac345a8d98cb7f766c9e365f7a1cf5f2c8b1b2b8d90c6cb6d7f7d0bcd95c7f80b3b5821a36530bedd6182ecd93c3a6c9642eff381b2385e6c860d8fc8b5deb0fdf48d8ec1bec978e2288a5a3bacf412c74cf420415af482f299fab942a0d8dd91780ac62f7c33d1200a5b028a0a57422b001670b9607767fc,0x11588d65b147f008590ecb3dc8f7a3580ab849b438da0c59ee016b6b80ab847d036830bc086dbf809d8766ce60086c93bfce26cfe013b167b8d9ec6ccef7f9e6bc06bdaeed2367b00ab8a080d983036770fb004ec20bb0d9cc7a93bfce50d9bc6cd6136672f7d231da36531b2392b0363b6b49036375b010b23a1d9645909b4d,0x3c8da5ce86815a92a12d1442688340a9446d261d11684b484808e8aca064bf60b04ba11968858834e712511b4794ff68062e58359841625a8010b0203d6806b31464bd9ed01acc204a1a24376d121204510406b308874b55c48a079189e33d106d0e367f0bd233d3595fa288368b167d85e6cde28cf4d68368b1b3b8d9ac7bd4,0x71d104573a1efe2d091107b5509b57b7f36ab022b8d2ace819b53a59b5190ec369f022b8be5c24da6ce879b33b7f3643022b8be695675d818822b83dd35e30af7a588a58f75e08ae45f76e85bac2a484663bb0e565fa84174afc58a43452afc279ccf34a73a07ac09e747e0a33e73c080f3a1e7c5a4350460ba7434a32031020,0xbc80f59b698db3cb1885cb44238843f043182f10a369f3a5aec4b664e2029082f4064f8a09b5f96b6789b59856022f359b3784f5d2d7664c62f9cb0c9f3a091b65ad68c45a6d8e0d1b61842b7d86d7e286d7608c36b712d01b59848d9ac8d91c8be5cadc16ecec375962be6b6229ed788232d12500a35e50511f1789b4d84b4a,0xeb504a34b566dde123e85e094636eb0ac1d345af04a333c456ed7cf6d36736b9b278128cacd2dc35f03d68128c6ba8a08afda588ab823109a3a22d096822ac739b7381788c607ad20bd004558db8c6dbe4e86966103108ab73bbec968110eca094b452e8bcb57a035e1d450db6c6dae0139c020709d0d9e92e88e839c169d0d2,0x24518874a5a2e5824535c46208ce78247c41b7f80c2d08c36fb009b7bb9e5044a5baca1b3b836532f66b87a541f1c2bfe0456c8422f484228a215a2b941966dd636f33a510e9442c231141a8c572cb49c18221a5a85cb2be73890ff04da3c182efa013b14d7896b5626a1d2d5e810d87520df63b8f2fd48443520174d2dc1ae1,0x9dd61802d600a2c801b33bac3016b14f408733a188a370b1b8391b3d8338c6cae08731b4d9d030338c8f3a84399d16034b115f11f1010e611ca311b8180f356b140c59a12c4318201458a21061e8902005ac1ad1eda8a21d3567140c9647c42c11d03f58251234120acb08412cf684201b0c09445121a289fc501ebb406c32c6,0x84647ca0145]) (by decide+kernel)
def stopd8_34:=stops 64 [0xfe2064c68fde081a4cb1d24b881a842b4a7f10309342426347e31283324204051c10ace976e0e833f128416da7f74206c48610eb11f3f70423a3d54692bdd21d7674a10b1e80934488e96234b1ab11dc42522b2a308a131a3610362458c58d4771210aca9fdfdd6085a12552ed57f7bf0db5ff9084be4840d3fec27fd1014eff,0x7233c9fff27ff08c51dcc2eed1dcc845dca24b8]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 1305 3460 [0x35e1d46e3e371b009ce01c184e86cf49744741ce0b4e89b3407acdc5c6e2658c42e208908e20aaf0010d817405ac21acd9fc9d369f2b01af3b96155ef7820e86e1eb7bc5557e042f817557e0b14868aafc217ccf519ba07ac085f47e0a33e73c08273a1e7c5a44741182e9d14e680c40827204ddf64b5ec59042304678efb25a,0x417b04016b145ecd6bd4bd888f86bdb5046641203130840ae2420da0c26cc61740b4f1b7d427ac2c0e045acb19ad5cdbac6e16372b3bec479885a315d1b9393c58ae59b8183288a22828dc9c2250086c3abd88128233c77d92d03d584009f81742335862905e203d5801af1b9193a25cc40c41eadceefb25a288a3a029221280,0x9fb5886304138c1005ac082c1486dc77c453d2d13cdd1c03358a21651883fc4cb1210b68c4f18936c42d65b9ba18783c6e7e0ff16f1855ad200ab842d18ae805ac2cd79647c300bf314406e763737249b99875ba6d0e15a01571d95a4ab2c42fcc6e5eb7bc5500a02fccb580b58a3a22802ae775865400b59002ae77586220f,0x6224013f086e08203d60463840d0dba525a40a1f6242016b7b13f9d1bb18dd7c6eb6c7e71408a78686eae76d1375302789b7b8dadc09af6fae380942a35944f3d45102423dff64b421df60b04505a335e5884086ea040ccf1b598dd3c251b4584055c8ff016b1d35196199e374b5b0410333c5114f415fb12462782e58250440,0x773274ddbc3686ed6120d6387bca2406523e7a8a2be467be8400e5811bb197bec451d29acdd7c817a06d7e04118e94d66eb6451888f865a851436fb09b5d80410427a0264c525f3c05ac2904c9973a2820802d61d121b7580ab8f7d08a20055c2c41050738eb2df4482313c408013f6b40118e013f201cb20231c1bb391ddd71,0x786e6612141b978dc3c2f33e7b8877d8bdf0cafc48a32d1087a1188dd3c1a52da3ea22845888a3a119e9bbda58908ea436a4180648e8763a0bcb4678905e6eee5e85a73d430c0314431828374b3315179b6591ee510eb4620db1c21d40608b65d05fd8128220507388a00d9857a17f657289090e92e90244dbfc6d86c7e751f3,0x849bc1967ee826efeb7e88a243a2512817821d10900a2c6bc01b3140c580944823005ac0868874d7802ae2818b96512f623df282094109686d400e58a009f901a1084b41288dcec1a08027625a422c4451023bad010d8ddec09004360dcdc28a201af0ba23a54035e02d7c91c4a00d78482f377724ad3b0b5f2b820035e021b2,0xa17e7b823b8b11bc197b88e806560d65103ce4e3e94c79669440195]) (by decide+kernel)
def stopd8_35:=stops 64 [0x300166de2b6939039cf27f263456d4bc74608a1002040a164bc54bc340934489891d27e00bfb06040abffc58f1f3bbc11fc010faef77e0dff21f2cdeeef4f27ffc86be43e8fc24d127c456d0d3baa3a5fdfdd42fe017708142c8c2e8ad63ffe166f6ad6793ffe435f2ffe10fa000e8a2048392a2049e4fff93ff83a286133cff,0x58943a55fe117b15b64e6073b08bcf321114]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 1085 3553 [0x3896820bc43ab1c4423de297e88810443a638844bc372fd4847a1199fcb045cf01caf59c15d0fe03e6e428a208c344cb286f22bf2118280d9ca24360842d1d40bfbf0d8b0d24c8f10e83f86b47b9efccff216f1d9623f7e1bb7862288a2131e51084f404119cc707f2881c8997e89093bc3283f84e5f8eeef044af7409434743,0x8a0bd0ba8036c27b4086b9ead4257c50d160f4bafe4f5d58c49f6216918e5d415cb320ba6bc06f702090dcf5d3536e0dee23bb3a022c16b6efd8812028755846062e5a00b8c11824e0625e99f1f85a9441b9126b336d59c624db8b1e1767588f470ed6ca310b424631210b72ca2172c6332addf621f70dfb1d3011d00cadad6,0x8cd7823b2708c10ff15af340964328c4264308cc8ea08c49ea01789afa7010dcf44494e3a2504f50a14802a708104607e388ca10e4d432fa174137f172c5acc97ddf621f705c120408a1a1a1168e9e88dfc74f65ca088e3a211e8b108111ecb288418e2388019b0834d3c891412f1f36d58c609efb0440953c663cb2a78cc796,0x43a032c5e2b45089e62115fe62a12c6310e944ae329969b8baf52883530c4bb12c8208f4e304107b93cd144bd825a504f404f43a6680c5e3a7b94119805474f43820b8e10f4030f09467394d780a4f994ec34c559a97f5430171cb22cbbec41ef813944213f8729e8391d431884f423109eb465a119e846213d2884f44df9416,0x874a0a05067315a858542044131c407ac113598ad040733499ba0bd820212f6704c013064edaf8228cf2f3704f200983276bb48cc9464d7b8c609474d47a28280e1c512f67c70e20f6af4c16a2859c40348036c84095f5ef2f10ac36ab6805c67721912142bf5d639165d67978826b004ed84cdc02a701e3386bd6d77d801b60,0xa278c1041a2890]) (by decide+kernel)
def stopd8_36:=stops 64 [0x17940b7a12f964feb07113fbcd1fc56f12ef7962f2434926bfe247f7748a12225e40886468ac68085953856d00039d176c039ca7117a0625066504050b6cf239687f48a75899fac79e468a15d225210da1d1a7fc4c74ddd8286de2e2bfbfdea458b5fdefc72fe192fa46df89401d3777fb08bf8a47fd209fc0040b6f0b73cff,0x22800c6fef000a63620597e8]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 1265 3574 [0x84421a4477e16134b1d10eb25ecf92ff3714297612cc3f0ca9c219d0c5b0804bc0b42805ec1bff9d5ac3efc590012f018b60d12e83f81446e782d0a017f06ff67502080a2321f3f4b219307ee3941b1020890383f3a8a0f9f8a22d040b8296246fb0e0ec3abd8706e38337b0444168b1121fb1022df629fc50e456a421107ec,0xb02f1223df7514760f3cb41df12013f6bdd13ec38771c398a839c168e00cea15ac3470de386b0460bb3d3f9400a98400fb81122109d421028e17c2402844b3774e19c32f409ba2d11c9ab75a304a3b2df609c3183101c2f81207622df609c2db58463a21a102be1a8891e184e15cece14c0fb6406709e96709612708e740e0cc,0xc15af2d00db201447c3004ec8a245a02238970a5819410e22c2706e42f0b45940fcb12e942a013b03cf044efa23ee8ad2310ba1ae7c5509bb4b5671260388f3a1c45810813a2031146716174bc803de00db0ea4ad94a9c43abe08c622d040b82962468ea093708b043043728ece20c8e01ce820691497cf09372030f070fe387,0x6e25040310977ec41c33810460820f7f4c50eac624d1881704ae8a7be8e18c5047447b2e8385f008e94f520137081c51b58c6096a058713617be88f86518817052d1efa38a31c4f84451d41c4d90712e385b09f1571d211ef84b3d431871363d4510efb108a1c8ad42c484918285a28904621d04143098ad42c11477c4013b4b,0x2f81899eaa05f3079c5387d0c90d7899e1a0f00b4ccf5521534607fb0445dc5a3b0642091d9c5584714e11d56a88a0824bc485b4ac656a01e5f0c4142151c178a311440ac043c31854208572b7f57df217dd423f8c382b0add6fdaa56ab7f56a3109a303edd462f60468a0cb1179688b17260cb1100336d602761d58c157145a,0x19e19ddb42312038b7211c6591e895fe21fecf44451141789567a8a7a204a2045a8a24425d0a28c8f88e31c53969e97f86c1296bbe0ec013f02b4a311c5990bc4f155aa504622d49c61916a38af243ce2fc856312b7d883c4f431821687ec4021e38c420561e24918ec48a3b2ff38bb0838b707890a8761c59847448e2bc0be6,0x6fe71fe05f31c7d8559c778e39cec0e35c5f77d38f71c79abe95825f0e3ac71c6afbfee8e502b0f0d123a1efa41dfe2885071de38eb0a9f505c0e34c0ac74c8aa555eb150448eaf60b9442838e71c71854fa8cf038cf02b1d48e37c838db210908404f7908b51c6b8af8a8555813de38d3027]) (by decide+kernel)
def stopd8_37:=stops 64 [0x733f7800335f741184805e3e38009b084b1276f30a247f8014c7800837d0b7bc97b61fc05e887cfcf4c7f884ba8fcf4ef25ec8fe005bd773d90fe02f37725d436f16f41ecde4bd7093a3fa84004be9dd274bf80bcddc9750dbc97d0009052f545e98ff109051f867964bd10ec592f3c05dd427f7800733f7418ef802ca0fef,0xade3fbbda44fef8c7f48ef29fb988be1000eee97be2f74255e46fd0d5791c647f78]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 1061 3638 [0x427a721e390b1e8ac11d3497f9c8388f9ea08c8fa0e40c8c704082009f8a1b09eb9ea2d77dd8e82787a043a08043c08a082213462102b0f0436cc632aaf90a82f123a8a3be240cf28838ff1c7b8586a9ce19f62b1d4db318caabe42a0891d0e71200a71441c7d8e3cc2c35440b867d8ac77d88affb108010f168877d9ed078ab,0x8469804fc8072c808d3072464712004fc946f7f8027e752046991a086dd28c2739d01ab0071c24f44a0820a3802960223c52d46e0ec40d59a8088f092890202705bf050a45fe723ed78ec9c108374723613af0d1d9389095084a3d2a742310fa2e782cf9c8bb30afb98d5a33df121bc63113a4f1822bce44c2e7012708365114,0xe1b968290729e1200e6646e5aaff1db0b5101ccc8d0436988cf50843b77cbfce52c0725e122272893d2d41ca38e50c1c9f8016353a37393b09d9ad14e726e08ce70448fb04030f0e8806fc5386bcd13757f8ed5374a71102239331ad3b27110029648e4bc84724e47a257fa1210a843a27a91c372ff392b01c9387448f947440,0xf1cad97bf7f872f6062f08b5e8d139335aefb11cab9dff6276027e391f3b6fce54c723e39331c8d89cb443a54edbf5afbfce47cb5a409c1083712ffd781a24764e081e0e051bce5dc72e68fc9aa8e5bc72d607df0d12211381b0125c4028063c72ce39637bac9ea72be395b0b9e726e124b84e22d12f62140a1239571ca98144,0x404fc734e2873464f9ccf962d5c92b7f8ece4ec939771cb3ad5ea13d091c399b27ce65d9454a6ae2d557f9cbf877ad24e72e63963031786311d0bc139575fe879ca8a83bcaaa08c61397f9cc98062f0ba7256d7a4e52c37fba72fe7613abfce63c1cc5818bc730e398323ae70d78bce54d7f9cbf9db075c96a272de396b14395,0xef891dfb113a4f18b9cf50efd87fe3d55ad2241a3a2203ff1fa8da92310ec004ec52552b748f9ce3a00f79057ca5a888139b30801cb09ca38b5bf10839a31ccd9d9cd7b20aa398f1cc58a2d79ca1849693802a60e701041402a6399f1ccb93eb21a9cc38e60c2e7393f0911394f5ca6a6e8beea494f9c8b83dda39ab146098b5,0x250845a63fb1084208c0137023d49e33d4510736e74f40e6dc3a18e2531c1283cf102919]) (by decide+kernel)
def stopd8_38:=stops 64 [0xe00836d7800733f780030409f5f70005ea1e0008c780062ff6c102417e8036d5befb4ff7d63e8025b405bbbea34f069897f7f70097d297cebfa83dc2dc96d1fc32d8fbbc89182028fd23065f2a223c08fe2e29fea888efe3fbc00399fba0cb7df5e01233f74118497f8014c6c4222fd003f28e000cd405bc4477d3fdf2856f77,0x8960e65e18e780081c47d9da0bd20460c5d]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 974 3694 [0x76ffc9b87d0eba9d4d354c4bfd2ffd53b45fe5164dc3ea9538aba055138299a6505de8754eb101e361021bc0fdfe9f505427298e9427f7c4de0804362f608031e0397e8fa7542784e534eaf6089e1c387120117890ea1250de370e503af7fd97f808027e17b0415ff9ad568b5271dfb044f0a806cc0208c620c71ca2d31c6312,0x5da9556b4968902288f441a247ca21d943aaa8036ce803de23e0247c423d12d4228844dd3077a9d49f93f4ca3bec12d0054c1ce02080802a615384cdcd52a221991cc77d9ce0dfe4e715384ddea95273d239c0952d6fd002dec944027a354b4e9a83bd52a4e7a47328e883275575ca94398742f89281e0a458c9b8213bd1aa0a,0x8a538cf321e49e5ca3122d294eb18a9cb44d4af08cc86423320804dcab86f38d4a21d883448652d2897b04b450231836a101134647cc99041a90728a0e187b4056364a64a30ab28ca416acfb0a60c208c4241c8727f568a9cdcaba18c48a3052c62107d8914e5a205420136d53f8684a33d29ea1084e33d38c42e710810ec005,0x890901b46227aa84554e75d8ea234a7b4420cd675fa182ca32914484898e98ad1539b098c6082086b5748c272a338d7d31d9eccfe621fbf8021e102f9dcf340d721ee86ff9010f6526430f44c3e08a062080b38427fca1bcc508242f614c189fc3e50059d901436523910f128187c9328910999ce5c42f62100732212818005f,0xf6226090fe5d020569462a6092718c64c124e1189279740a0112d29c0e1c45191328c828a5a281314d14e1a69351c11794e36a0d618fb096664a0a6921e8b4010f0a4530fd63184b3320098a2d178640050c90f9c66412094482199ecdbf10242f60a7ec54c84c56940c9c2308e67f304484a2101260c9929]) (by decide+kernel)
def stopd8_39:=stops 64 [0x8963debdf5f7a00737d7419ae849a9fda01231427dc4a7fa8074c77eb05ea01436d780023021d0923a18c4a16147b7d5576db01ba888b02ad814a600408f4fbe85287f00112c7800733f7800335f780023021d0923c0031bfbc00298226413ea50a7f8041bb888a05297f1cadc0060813eaed05e9023063771460010240ff5,0x3123a411140a541555f5e0]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 1840 3726 [0x7f81d3a5b02e090201838a312b4ec4c761e3b0b1d8382a3b0320ebfcbd8ad13af71d7784a08060e475c60d3adf3a513388060e136d0e95c1d7db5ab855ec420ebdc08ebad91c85379d6fefe05379075d63a571d798bee82f621075de03aeb08701670535844ebacff9d29833ae70814d674067c71875c60772218c3adf03b912,0x476a613b4f0285216c2311c11da5917e5b2825104b886f04a67c75073c1704768e5ee218c406f288409020b6768603b3f02096076760dcecdc1b1d9d998b6dc3b2f0043584511411d961a2443b6d06cecac1d9384252dd206772274510874a1a24973b231d8f8ec6c7bcb4ce0cee3b1706c76d88e18630ec0c0e9d2fb9d2461d,0x59de770e4038641db79d23e70fbd9206b387c214c033e4db0148408215086f00c6c23acf96d4437806361111d9b816230762eb6230613780636041d8720de77063b7f0e8a379dbd83b77022b9c0edcc1db792031b1a24587c22feb700c6c20e94379db58ed9c20f260d9bc3b63201e4c1daf91c34446f0793076b63b573a9141,0x71dd185d8788bcb84c3c773e3b9b00e18ee5c1db99d23eb0fc5843c13dcdf4dbf74504a307e1c5188482086edc47778af967b88a1a07726b603be0d88908e32c01c3201df1a219c11f830b2f8471d6e03be3b8f0224559d6ddba2e891de901a99c47784fb6747dfc3e9e1221068ce5fbbd2748f06c0c93d3b1b0841a1ee5f9dc,0x7160476f6104621f9b02055ec421ef890b6507e5c0bd784b9c2e364e3b3f1d9385c48053c318772e0ee1c08eddc208c43f26040abd88404485b4ae529e02ef143d849f7ce91e387e3c3ea612328e17ab0b3184b7c23963b4b0943b8070c3a5f6f8d8992768e0f3b3b0261e3b231d8fadbb743600e18419c4cb4775e3bab0a3ba,0xf609718744abc1bc492e778e3bc31ddf8f7969033b8ec5d6ceecd2fcf1077763bb77be595118308bf8eecc8465c23266742066124b0481966c55e22e22817459c5144db0bf15e896ce5b4af17b70bdb8d8022ef623b9f22fc446311497402118907e21bc494cf8adfd83f3e05ecc25d6436563b431d95b9e240022e18c3b9b07,0x73a28361e0784017f907816114421e03b9e1e0185d2519c4f4702ff1dff8efec80d9cefdc9100bfc90246f0b683677e60efbc2409413beb1df38ef8c7b882766e3bd31def8018f5b877b60086b0bc98a20d170b0ecb16e3090b72fcf1077463bd77be57516230b0f8ef4c858cc2c5e67427ce124b41b3bcf077961201b706772,0xb79bace86f2aec5727a9e1f926825f804ce09f6ce83efe1f4f1dfd9277c63bbf068097183dd078762fcf0dc78660f0bc07856483c2701338a1e119d6f6a913d1c099c03863c232028337b5401338f07c76de748f9c3ef6485b08c4704783645f8209edfb25c77d82533f2e839e08f05cbdc18d1410de242dc63329a81e0981d8,0x5403863c6b1db99d23eb0fc5936c4f4701c301338f08cea5014186eaa16c119c81402fe1d1bbaa4bf0119c083f0e4fb9e33906c3c630884804ce3c5f1e2d9d10d878ae470f14c2251acd3dde603be0070c236e03be3c4f1e259d1f8324ef5d6ceedc814788e408788602670a3a7b00bf8b79ba3795762b945522286c470099c8,0xf27c8231d1002ee3c9b238c484e00bb90a3c972043c932141d3f8ce62eb31b598a55575ea3f4d4f06c05de3c1700e189f7ce91e387e3c3ea63bff24651c77d63be71dd18ef1c77863bbb0791e02ef09e458070c2555167b599f4d523af5743bbb09dd585e4c790e3ba320f20c05de3c7f1e3d83c7701e39920f1bc8a1e119375,0x9e1e3b8f0bc8162eb7354a41dbb84061c00bb8a243f26485b08c7725a84e00c78018f00a7801171e558170063c1e399d3c2b64d509c5c1041008b8439e31839f3c971e238743cbf1e5d856319a3d474f2dc796608c49ce00c78f2bc8018f002363cab020b878de49e138f29c0a975ece78205fd879260f10c513c108c49e518,0xf3cc79de1d112807fc87e7c781e3bf31de78230063c79d63ce723ccb0203fe4031e1288129cf1003fe0f1fc786e427a75b8aa007fc8f38c8ededec487e6c90b68018f21040baf62f673fd878f60f0cc0827b73cdf1e6d82a0479ae3cd30ea12200c3801770b8fcb8f02c77de3bcb0799e170f32c09e638f30c228c011b002ee1,0xfd88f46c7a2e105032d1b578b83396d08f40c7a263d0f1b47a163d072bc5c451d96ce2289b61e818d8240cb362af1171140ba2ce28a26d85f8af44b672da579e818f40c6c1007fc79fe15e279f63cf706f10208b8ee7c4cb801238d9e678121008048e3c831e1d9d16dea91024708a4b89bd216f3e048e007fc031e01ff05408,0x46325]) (by decide+kernel)
def stopd8_40:=stops 64 [0x7c61f3f8aaa7d00112c7bd7bebef400e6fae8335d09363fb5237dc4a00e9babdf40306eaf00046043a1247431bebe6da1aaa00122df5e001ccfde000cd7de0008c0874248d860a606a9000914fe393f0caf84418bf8a1e14faf7e522bf8ababe94a844abf9eda7e382012f8e2fc44c325f2032009468084226313f849a2420fd,0x90c400bef43608dfe40c6eed873d400a]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 1873 3911 [0x900b9c68bf66ec4600b9b283690299a7ef893a399fbd630054d915e0299a689d0030e04de65015c632227283ec42d6623dd3528f7989bc2b8cec8f2ff16b33a9225321928909147449b8afff60a1227cf59ba2504bff226420acea45acc2ec319e6df082b01dd49047b9efccff2542e8914265087c115be0e71ef199f0417407,0x1b32200aac3a519cf38c470581dd53fd528e0155b26410dbaf1990c944848a3a24dc57f9442234129fc821b74019f7b0436650157e3208011b3a8e217855faff13130ec146cf35426263dc9e6a902afd90436ea6f9424c50bf8224083ec1408c637ba7698890118c68bf66ebc664de2026200b9c094408267886f05a3ba76988,0xf8114c0153005ce17e4c8e600bb80c5be1b47091b7b0a8359c9354cbfc94c246c0891d8989801c320cf2e888223a5128933d2fe537782ea4de60133bdca157b111a606f2d3005030726473094a8e881d98c886f4bf8e884208c401d991c4f03ba342d4403b30990436bd83efa409d029bf010de0a38c41aff627aca2fc493874,0x6e1841412f4223a47e623cb14c88460ddfdbcf70762ce89e92cc110041e8f0ff7f9b7e40f49415123ef64445fdee10a674067cec8668020f01c3a39c0e129526aa069b8010984ad750928ec51bf2641bac1c9ce734de037591c7221156b0107a3c759c4e4c87156b078ffeaa037588aa921511d30823a6061304771d4c86600f,0x45088e920188f3c0b378476cdf006dc17c1d8f3a1e10cdd98ccd66df01b733c961c588d910261e021308d183c72036eca4a5a891ff84070c09ee75bf8994ce3c3722c3e48084c0911fd90088ecb04125f6e7bede00c3848fc9411d272b6c0d2c4bc448f78cb03edc0d2c683923f702cd611d75b8069626aa3b2c762ad6b62e9,0x4f13132073222739a6f06eb0b118587d91211316370b15a3c75589c81c3878f2dc700dd62a2a575413c894241300b3f847adce0ecd9d27c4c967ef0062c2401f8c61a64a625151501240f02167b08f3840477d9efea64f3270240b00b3b8478c3b2e09f932998224030e18c44ca4c9d054d404901c08b398477c504744fa6573,0x1efc01d3047e623cb5a6e84f345988c18058dd1e1f467bf0e643291901d31404ddb12a925e4e03a601b7651b61d528074c04ce326a47de74067da99ccc45fc2c5616519464148107d828de83a2dcf00c660761c0e888df93215be0e4e73990e69878f34b72c6f0adf08cd8463d912322306117f478eab1390de056f8b3a9735c,0x1c31af523ff3adf339a7cc09c100e9972608a436cfadb161f08c780893214a1402f64ea2d0aa7bf0224c11fd865c7e50ee67de21200e989eae5d11dccfbcc889499d53d52a81a5801b7094b700d2c12f5c91fb9d96633479db477e3901d3146248880bd85caaeab2aa1f2dd716e99222827bc01d32172abb2f565542ddb6528,0xd3d996ef844e33c4071b811041f88738c608c266331d0393ab18c5ce9250046c20df9f7c0de07c5b208cf35349bcf3ce088c608718c741072274728e31221502adf57ea036e606aeca351208036e0900c479e379ba1e873479afcd8e6196ffbf2036e24fa8cbd7fa891d162336cc466d90f465be1cc8652328a726367d52036e,0x1bc5013a1041200c58ae68f34278eab9ea9018b201ff1df50240f3becf7d7e6ef32710de8062c0867a38c41effb0b6624cc09c56e070a81071d424401770030e240b26cc27599b8cc32cf3220e8061c2519ce51889fd33b9a058eab82a92741d15101770030e0901ce89539b5cc631d2de3021a4e06f038dc07e698cf0de10cd,0x4fafcc8f332a9f7271b120b8067c094b873c44f216f3ae677f31d8041e0480d10e87b9cff2b25bf6ca3b3a1771e7b89f5927b9cff28f7744acc033eb61f2f18ff7761380316c8030ee704386fdf098242042319a6cddbaaa9400c7802cb003163788114018b20e3a2244062c4826f7d5e6e93b0cde67ef08c37a03fbe138a989,0x3219289091412fda809b99045129fc91f93ddd241f0fd5922d06074edbb17b1089ca2f608eca22669a5154d6a216f7928be2085c3e482138f8906c3f4e1aff5a61e6e20ffcbb748ff71ca7f21c085738ccd5aa5dbb90c8255f43fe2401826e82e1f255a1a34]) (by decide+kernel)
def stopd8_41:=stops 64 [0xd31bfec17b8450dbdd0a2b03357f840a16eed838d81b2c127300081567cfef7e397f0c97d22ef00e9bbbfd840874fef7e5aebf8e2abeffa3d2bf8d9afaf7e1b6bff20097c2251efc72fe18afa45de49d377d84ffa0029d02aa9fc0044b1efdefefbf0039bfba0cd7c24d4fef00918a13fe253fdc03a63bfd82f700a1b79218fb,0x66be126a7f78048c509ff129fee01]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 2228 4056 [0x287f1bb2cccfa93918909c03b6287f96c73fc71fe19200ab9278794b43e64550909481009383846734042cff87f7e048d3fd7bc7a57b0fdec907ef60297cea0359c059c052f87fcfeec7f6e00a8d875528067c50fdfc08968bc0fdfc2413a1fd98050c3b0f87f5e123fab0228dc4fe9c7f461bc2a36e0b4e24233a3f5e4e6dbb,0x7f5e0fffc17019588a5fe50ffec2f2d29531bb1cccea9ffb88b5c03b6287fe6c73fef2013b1fe99ff75d9ff595adfc111f3fe702bccc7aa0402169b9091680806d84e87fc604adaf87c12013b24020ab431127271215847340dc400b3848058ced200cf8ff7c7fb63fd71fe9907d2202ce07fc3e1fd583587f9e4f2ff41baf2d,0xc8086403f201d900dc8066402f13f19d23d30fab92329616870979848ca34c4f8805637402720118401f200d8400720ff6c80a5ce9fc181777d520a380cb91fc184280bcd77d4619dccccda9ef5401720099d242f0fd993ec400b39202e0706082f2d3774076c239381b81f400f3a80161001ce88006013b1feb8ff0c81ff0f8,0x2c21fef847f0e13c6eeaa4098c03e647f0e13c5e809fd7755004c65f9dccccca9ef57490cc3f6e4813a37402308016743fdf25da794bfc4c33336a80c6405f080b64057027fde1409fe3802972137aa0239014c809e404b0ced5d2efae3952e0b16f9922288474202380a5c219dabacf45df5c72a5cde3f730a3814ab8dca20,0x19f1370098cec4089ff98413fcb0a4dea280fe408b20439020c33b574bbab8e54b84c5bee4804c64901fc25fd01ec28676aeda8bbab8e54b9cc7eee48bc40263203b901cc80de406b13f39d23d70fad92329e168b097b848cfbcd31d8461ff984a1fe5844067278e85c1e488a2288120179694ad8a21c6e11fee51009c21d890,0xf60a378ff553f933a2406cf002ee10506c409f0806af21026c094673c10b889e0affaa7f1e76eda880d5e136de600bb914487efc90b72e2e7fb117b597b82b79882310fdf81282083ec4202242d820a1d1289423fbc02630204b8dccfc4a2ff762049bdc408f47ba80562890902255fe028058c09375f988cca85fba486e01db,0xcb39c3b406c6f785b802a61035c8e2081a64f4819e40cb00103909115caa7aeb50065c206385a061926dd028c7bd026ce8a05f816817640b74b168f5b11f30968908e2009f90902cc2057900d768baaad5da97f9fd78777655035d89c2dd16888a739d0027e40af2165ade0502ac5fe7f561d96e859a0cb4814e420518112041,0x51c620d79414f3f3aa76249d03fc81f6040ef33c40e70e82519ce7188e00fb8fd2a7f361575d52903dc81e615e6231aaebc62077902097f8a416acee4bc1d372c5a5d6dd82d5840eb3a027e40e7080d8dea07192440363003e61037c9e81b649036320538f7a04f9d1b7962d26b623ee036322d1d1211c406c61d756eaba54bf,0x6f21045c094673c10ba0dc5044c7aedd351021bc26dacc017722890fe39216c1173fd89043cbd056b3104621fc702504107d884044db013788216404b5841077b09d144fb043741031eba24096b002ee103f3081ae1004fc97f1d1084118803f32389e7e553f9f3a37554403f3215662316abd83efa409c50027e1d4df808ec7,0xc3f9648b4dad9bba2505bf7413717fbb412727c019724bb4113208784103079fcb904fce82138413b239ea5fc104045e0213bd890dd209b8f5d1b9ea20213909f3118355ec1f7d204e088443b11463be290dd71d93a099904bc8f4412b08020708a24739fd890dd20938f455d154a4123208f851988c2abaf1828f4411b0808,0x88f7db882f61105dc82e6752446e20b785a7ddb9aa915ba0b581620b39058c22d3eb69f413b23802a6007dc2402970822e4208393a31882b60482306dc51688e6e37e82be56f7d476209edd0a0ad90887620962096a79ce2c5ddd5055c3b39e1b2c4155b89223845054c9e829e053f248296b6828e127f4e41433a5422884491,0x78563e5e6a0d3812ff095b9d6fedcdbe8346094720cfaddfe8336019720cb90bcb9d170f245b9c1e78d63d0820c39064c831e083720c59051df8d4b8bd5b33cabeece2830e163f09f7936c022b24889b883064f76372d520456b7116a35b768256112075905fc2402630823642085bdee941f61bdba29682470022b0027ed71d,0xaa5c763d996f5bfc768120e782cac839641c720a7befa971b8fe65c555feb5e2f769d6aa9e242288fe2c544e5640e8647f1610497b3efe03a18b87c17d070c837e4df0857265c39e827edfbd7dcb85d533b39897d8021302406824ea0dd906dc13f641b320a5bf0a9719aae677d4468c3b103727dd20d38120d7829ec8356b62,0xb8043c83e641ef24dfc4f0f2daaeca5a08124ab0c1389b7f069f082ac324359f7f101a7c2107aced079c83c61077c01e1a555e48541fbd84ea069f23f7b0821acfbf80d3e042fa0e1906fc9be10ae48461fbfbd8225a2f13f7f247441db00878bfc3c16fc04bfc1d786894bf6abb2e1b17f93883ae0b6720e9902c655282a6fb,0x4766ba96ad8b4ec21e217808799e4d750be08a11584043c842273b4223210f83c2f96cdd5750aff11421b14761a493998913d7f83db9d81ab10d47403db8bfcdfd210b9be02c64213241083c21059081d7fa101907a42b3dbf817c3ca3bd7ad5507fc9e83f6bfca22c29b32fea4e5e244b37c482b3cec356ff689ad55217fa0f,0x771d4b90c1971581d3ceb7c403a7876b7fb4b8ea213a3a01d3c5fe07a1339df624263084be74425b212b9081c283de0713017c3d5aaa28ed094c849eb92a5c7e565c4e295f2071325ccbeaa12588b6cdfbfd0838e07130ec8fa123917ed2e4aba17fa12181c4c847e108ec84062fba846e42332b3b996b549d888fa1178421b1,0x21418092c84fe427b084ee4273084be42105900cb841fc18597154499d8ccbda9eb5426f21359d24530fe99233d014b91fc1828a40bcc5c557410edfe3bf947]) (by decide+kernel)
def stopd8_42:=stops 64 [0xa16da7f1ccdc33577d3a456ee857d4d80766eef000e67ed8335f7d7a457eeb133715f4ec9fc73370cc16b80949dc727e19825f10749484369fc225839978669f8942e7002e29bc727e18afe26eec14367171412b201a901268913123a088d0a2a066a085a050a071a06ca093a055a0aaafef00044b1efdefefbf0039bf8608df,0xe4fc3624be52e8532b7930a067]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 1631 4194 [0x213d842633a2107937fa79575512a21d968215f90aec215b90acc0a11f850283e610a1bdabc3517eea032e42af215590a9c85464287449557957a3aa2ac714b184a23c853e429b214b90a4c851e428b13f59d23db0faf9232a617bb0b5384c0c23f61074c0496141cb0850e0197179544624a8558e49d1d5d106cc83561067d9,0xf99216baff5fd0b4c9073c5e551b624a8559649d1d5d106dc835ef7a0d1b2003e6042433a5107dc9782afd56ff42cf0216593d0b1cedd494b384a24c03e642c307943b841d70a0e7811777ffb0474109fc22ff1213184420f08206a9eb69aa01f3155537eaa1d57ca8922b87f5c90404c6440d44f114813f8da6ae84e801f3,0x8ea97605661d37f1232b616af37c40acc3bbfbb4fbd1d5d106ecdf37902b35fe8506288410ed6d35112aaa0a1d57caba48b66f881599da480b1b69aba4bf3e0566007cd7f88114243097fa0fb90ded520e790bdc85e642ef217590b5d12555e55e8ea8ab2c90b9c85c642df216d89fbce91ef87d8c919570bdf85aac260e11ff,0xdf10cac128e1d0be1e2d661d80b5b9be128e67a96013f6432707a191a52ad79530f716a590be38482c1b020dc08fec156717d399d0c2c864e0f4323218f9d944b820dc3a5f13f3086364317250c4c3395676a861e09fb218583c0d5fe053b924827bd1c07cc2183829dc00cb84825fe860642ff085f60f75d81598146eb7f74e,0x79dafaa8446421f0797d212acf003a1842acf2497b3efe03a18b4fc5f41e720f184343090f946b5dd4c3ec5a9e2973144f816bb098590cfceca26c13f62f8883d23a262676106e430b06fd8804be3c5f56433b219b810c2c1e95c4120f37c29eccf52d0cec866e6fa0a7b0825762f8866674f6a9f15020dc1e128e968bfd0cbc,0x1e5fe021e67828e6ab7fb50d7c1e9288425fe5fe86a60b6717dd76245e1a927d6b9a98818b55cea0b6721ad83ca26d7f8886a60b670466bc765f262fb31ef10d5cfd5650ad75530ff16a9914519243535fe165608cd796738bebc7bd1eff43530595874be250b2c858e434f21a583ca25cec1bcaa88f8bc4bcaa08a1a39d808,0x511688344a4223210fb66657c415d389c55d12823a83103a790a04082b6337f7401c4c86de1bfc0f4bc15043930ed0e3c87161594bb9038990e1c1fbf8886ae071308bf4a91f10e0c037e437f17c43a029086c06914201edc03ebb408e1e03db917dd050dec21bb83cf50dcc3b4821b78a5fe021e45f74d6086d61da1b390d8c,0x65c5124e12e2f6094e738017e1076cef8ccb5ac0fb0b59c3a8746439b7b0b58c3a873e4397005f84df82421b2013b01f3af64b9456020968a4538ea047043a705a0944882204714518208123e8a712b50bd21158013b11f1d0560a1d1810e7c205ec4844e07434dc56fb0448489f137aba251003de439b0872e08cd7a74cf4,0x6043bf0877628874e11002a36b114838641bf27b67df310107c5354127d544e2eb4631208c4a1db90ebc86312876643ab0876e043b304620f5811b888a22868e89f292a9e565fb10ebc8041f21d5bd8874e2d108a1a241e720f1bae61fe2442ca5aa7b5965114678b9fec483be5ee9231fc6243f2d97f647ce3124e2fe718927,0x10e7f620118c41f31cf3289e4edf81f94b441ef6be9998838b5cc8786276fc48e1f815025a33c178bfa1b78f4d7ecd72718c4f38bfa10f4c21e784bd8810dac804d47ab6e1b88a22968eeb86894f04029643cb0878e10f0c529d33d14421d2dd7288014b141436721b1817a229c47eb6e28631de717f43bf228c74170065c877,0xff811080daf86726d6b5aa1f3b9d1461b887f658ce79af43f76b802964f2887e610fbc90fac029643e7021a505026782d121f1b5c50f7c20133c841ff20fd93f8e60eeb7a8029628a70099e0a3a944eea4e6e245f1460a5e887b6f621eb8a210462782bd890f4c87966fc4718adf620fb8e59944f2710738879e43c700a992a7,0xd12087f2e51107c200bf046220d923aad016302437b2f44883f9745002fc20e78243772f7121188e3106f02777c4238bf968841e4edcd0fcdce8054c3be882e11c11082c9dd9a1f7b9c046cd18882e1104c02de440f22d04207726e73df9a2059101df1d50fec87d643db00cae28aa513aaa4403116f8a1bc09ddf11c016f21,0x20510ac9109c883e5ce86303f442b146243f9758c45a31890fe5d109c200bf1443b288846482b5d]) (by decide+kernel)
def stopd8_43:=stops 64 [0xd07bd129d5f7dd3082aaafbc00112c79f6efbe7c730695af86eb1f3e89afaadb4f5036ae276c0bb66e60fab5f7ee845b07bd894eb7dfba18c32f8e65e1824d678031b4de393f0c1268be39978648d3dd07bb032d9912280080a6f7800733f6c196fa409365e1ee819699104053f8e66e19ab94bb0a65b3930e25360019f88ff7,0x1122ada281a09da05da6e41f557df7422]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 1490 3883 [0x211990e2c00d7bd3feb03bb630af1750af357e7e26287a3e3cbb0c620e78210e1d9f57dd12aaf355c654109443a5106fa8c4f38bfa21f914624011b002a6443b73946279e5d046279c25d02489ce20058d2e8443f0887612100e1e10886e44330885e1d780b18dc44217241daf754038783f0f14cfb25c633df41189e728c8fa,0x18c11423f1ff7874445b222592b28c778aa9394b511ac200bf027443ff2b429aa28476004ec3a503f40908b415cb81b8a233844632445f222d879d0214393211b849f012f1f8b8a1e918f2fc8f2f137006fc845e1d2d46a12ec15a88ae17a2299113c9112c210af307e043613a035e3fe77a8e3b39c5111c0935110c02f1438f,0x808a12b9009d9120c88f60271102ad0572e26fd120c8816044253022745a21091ce94447f0ec4df96a0fdd3ffb223d84880e0447722398b5093c7ffe1df1152704053c880619e21092d6e7feee26a50de80193138911bc84467222b9bf0abd888d640bd96a12183ff30eb8e888c644530ac9ca222f9113ccf126fd08203f10e7,0x885164163205b900bc894e37fafb1128cd18801870080a5612893e449b224b9124c318ef0152717f28c7781a93802a697014f0cf1099cea007b83a9394168cb5231bf122459121c738bf884c675002c891ee12a4e02a61bf03f44171ce00a98425f3a800ee16a4e891644870a2098b4a5a884b675000dc3543f097011d440f16,0xa78231214b8403b02cdf6a23a27f8015308a08e8c62005dc00a9913ec220405ce11100b886310a4c201b86d80c38113dc89e6144ef22759139c89c644df226d9135c094673a005ddec490a3c84d64167205d8403320099134c2267805a8bea6fd501e321132c898e018722518a2261912fc897644b72259912bc912ac0053bd,0x8fcac23cd30226785a25381229f84210a1c81864fa29d96f750065c2017984a05884537229999e914bc8a5645272291900c384a339ca310a14f909bc82d640bf08086401702c96a2ea9be550a0451f5b017722519146c8a2e08c451322878448061c3188536100fcadfb1128cd188e00bb801fb0e84622859141c2210450300,0x8eeef5270065c318905c019722bb84210032e416f20639011c8ac6378a89134c014bbd881622b999e22b7922b59159c088e73a15790aac80a613e8ac6de6a7e5e11e6b810cf455f23802a61144510e8040e1222ad908aae42d00a9908aa6422a799e22a584128291dd04e71200fb810a9c8546404f2025914edbd55151c24543,0x80be401f1416a2ca9ba553c3f371f8f8a1e6f8f31c22939138cb1828005cc02a60173018b9163c8b16015334624856e427320bb9033c202d9006c22b58453f22c39160c0b516d4dd6a03ae0fccc7e362879b63cc308a464503226f9135c895698c01530df8062e28ce718c42b320b99032c80ae456722bf915ec6ed51136c31,0x600153002e61022d39168c8ade454b0ef389114bc89de18cf784600a99167c8b36e7120054c08238802e6f6204a13f9009c22782c748aea7e4611e65908a5644eb141e74813a0054c3a33c400b9924673846213d8402309e249c10437e0857e40630bdcea244e7002e62821f8e94622cb9164c056645189215d909dc82f640d3,0x771445ff22fd917dc8be6446abc54ba2be6d50030e45cf08bde45eb22f39178c8bbe45db22eb845d3022e7863100a5645cb22e39170c8b7e45bb0200b98c7e745b722d9916bc8b561022b99153c3a8487e8a6e44f70c608b80b98054c228cf00c5c510a0c805640b4a2aaa51f9384799e74453322798a008b863045c005cc02a,0x8108cde1195c0b2e6af975119ac8cce288cc6465f08c86461f22fb917cc8ba608c465b232b80402f323298020723279192c0801871446472321910aaef52e7af995400bb9173c8c7e463b08c6e4633022e78231003f6462f08c56462723118461f09186c00a9bd880177002a646177b10030e461323079182c8c0e4603084801,0x1537b11aac8d9e46cb08c0e0450131c8d8e46c30905388d7e46bb23518117fc801f7235b91acc8d5e46ab235397b04448d46119bc08b04ff9551191c8bf608c469f234d9002a646970a3803ee466f08a3a088a245a34991a3c234591a1c2015323418467f233d8519dc8ce648cde02070cf42e82089007dc0]) (by decide+kernel)
def stopd8_44:=stops 64 [0x124bf143cf4ff898c143771712d4256bfb422eaf94cade5262aa8d0ea8aaafed0d6a14a8aaa7d11757ca4d07557f7fd1ad3fc014aa7d36541fb42dd419940cd414740b1428944ab431d44a9428f2fc70a3a341629fcd959796eb370cd60a3b02c58512c4ab618eb12a5400a3d4385551f8a3a05890031d4fe34aaf86e906449f,0x6263050ddc5c44ad0126891312302d4efe8d3c2a]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 1330 4469 [0x571e988840834b311c74b573a4375cc2aa2f30ea62555ca8ecd02c8095c6a3719a7ac795b79741cf0462d57b89e21d04453df1013a35b848c26005cc1188dbe46db02428d6646776b15efea188f8b63c23279183dec1402e6015300a98120173235791a9c8ce6465b236b91b4dacd7c0a862362d8b08c96462323059180d908c,0x9007e3185e54562a04fec294b5b9499877d891c1c8e06e78900b88102f6a2b35289e118253df1204e00b991bfdcf0413a52f5ec41cf08c45f5456aa5b276fc4805c46bc0bfa8add7d84e05450437890b7051bec00b98148dee46f3237791bac8036f1c9fb12030aa0b4d58eeb6e84dc4511411dd756a12ec10e88dce4009f802,0xe717f471f245ffec40aa8ad53eaaad5471b177589efdadfd5f6089f8989094112e2a5cd553a8ed1c6c6826134958e6b6e01b784511411dd717f1216e8e2e0d4c4421d17f0095c009f8471d06966b9d22ffae8baa9775552aaad51c2c681e0095c8e26470f34b58eab6edf88418154feaed1c2c5dce312ae275d7e4b512279388,0x319ef475b00e4954757006de09ca4dc8ea648e9e474b08e8e128cf7802e6474314f7a0473f04e21bd1cec8e6e47330c6229688013f6ba0404fc03962ff3004ae48e5e472b238dacddf1d0523a45ae84584d4dc4ec06bdaf49e0bc04fc51560095c1a8e4e12368e4628cf7a296a0147091fdd7425189fef18c74bbbc4e2fe3189,0xc16f554aae88901aac68900bbae304b51e2c8f0e08c750188a6bcd23c191dfc118280c44a3bd80402572045051dec23b792077ded405218cf7a381b78025723b78451dd7d788a253cf7a3bb91dcc04ae48ede036f0ef83ae87475e804fcad669084888a0a11dbc91d6daad7beaebc4f404ae476b23b38a23b191d7c23a391cfc,0xe3cd188dee084ca242451d126e2bffd828d04a7da2a8a37ababdf2891bcc894fda28829015ad7f83a8d341f0abfc761a0f9202b59a3a8a38ababdf282031e11bbc81293041051c40824018f212d6aa8d5d0d06c220bde378200c797b07df4813cb8b9fec45b557b827183ef82b1884044813a46eb0825a63a08285ec351bc1aa,0x23d991ebc8f461028a246f723db8cfddf45feed1eac8f3e056b144228b9dd424a1ba1dd789402b59633de51237991ecc02b584768f4e479b2bc42ee86c57a1d67122bc48dde47af00bde147ab23d3811237591e8c0355851e7c8f360d80a9846fb0e823cb8a204700a7c1ce51891695542a86fc1468464a1a1a8a36aba23c991,0x118ac8f8801ef08810400f78a2041235c5003de47e308fbe3bbaeb854bbd2876d4eeaba3ac2a5c06a3ed92b6ad1f5c1502b0135f02180591f5ccfa8d7baa8460a56e822f64b9ae20a1153a04147d323e791f2dec47c72b108c408409047d5fb1144006dbd8ae9c4054c8f8608c4208c01470ea1223df91eec31891bec53a47b7,0xa204897f62b14284253821480b24038148037b11ffcac7d8810210223fec57ec4210bd9ae084504019b0027e0d747fb15f47f723f982315b4647fd88486a75426ebaa74532e136554a23f7abe8fd647e72b1007bc]) (by decide+kernel)
def stopd8_45:=stops 64 [0xd12bd126d2fd51bbcbfa4ecafdd11fa074d07efb27f10142995bc985033d3fa474cbc57d3b304fe7c7890e8b753f3d70c48e8a53c0a346ce8490c851cf513bd1ceca5083a5f98083a4a21b4083a4a3374065a645fc33d3ba474cdfb24a40bd2ee20ec94a1817ac137883a4a509fc24cbf17160b7b848fe90d953f4ad012b60ff,0x1fb489fb8387f1fb48e8f979ee87f48e99f8e9a0fd8afa0f75d27f485ff673f4688f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 1068 3096 [0xdb58810162243a724a04148176b1008a29c4506b0cdb4a7481b240b920fb1006d84a1a3a2004ec511fbc15f06cea12d09021d3812868e82624eb79dccc40a568b104c74eabc51203c7fa3f591f9d2c48a32d002fc0903a020804ec043619710a28bfa409924813081102900f7811dd794e3ec424411a202161203c0859567fa1,0x44090847fb25ecb4482f02403362be090564827141a598200d78b4f51fdc8fe6108009d8dbfdaf25d002c68f8a4823145fd00e39208c21026b8204004ec6deed794e00a58442310221408114e58c145a874e480323e99202c900e47cf23e5a58902408da53a4240f847d36b0cd1b69c1751ffc8f8e1108409141608891020a40,0xf83fd216c90ae5ecb42305892465a52d106e8e484b0bd6b494313350ced45a2429b5e012f9213d47313d212c0820f39078c5122d211c9086965120dc22d7e483f16a41d8025f12d0dbec483700b0a84b6c5a20422419a58c62419bd92d0da8042c22288422842015f4b18c484822d9442d4c62017318810b12d88c402cb62311,0x4883243f9028796487b22890e8200a5834a278248c401178a3128e3107f94487747d7b1002c60487347ca7a90c64290d628bfa18c4242f92486f6b8900b583fd24359219c3188f44009f8400a593cf5216c90ae421040fb045ffd81256117a4402162d4250125658cb44a0895802ae5eeb0ff486322885ec1005ac009f835a42,0x19b00c3e0411220d102ea0491461d43e308375724f654187d2ce7a44f8019b00c3e2dd7f62f414027e489b20b7b21225c20e711d488f6b8282dec6a449add0911e10ea1ef8412046ea613d375d0462107d8f6d4a21050f6c09116487b0a1e58a7a21eb84910e1d0135c5ec453dd681222c910e28c4247a2004fc22802964f3d,0x43fb1443d3023ffd7f6212122fc9245db5c4805ac00ab921e986339e2288d78eeba12882310fdc2005adac122ec3a7a91e82228ea45b911bc090d6482321f590f9c878648b324578a0a111bad83d48ab1ae81d1dec48a76c1518cf7a451863047434e2fc9e9106487f2061f0ba91ae0b49219c006d8e40ce828314030f8a4b10,0x2de28c7501a411881dcdcc3c1123a85ffd8921ed8e290d486f231f9dd0967a8]) (by decide+kernel)
def stopd8_46:=stops 64 [0x50d75300d30047fe426367ed850d842a9183128333912ffc5fe8065a64101469e27127f2971554de22eaf8eaafe35b897dbfb1fca64b75379ebe2469e1f1205550b74ff2611fd5eda2d920cf71f4622d940aaa16e9fe19eb229edda55f767c4bedfc8bf70fe312a48db8cca032d9912304049d14ba7e6d21fd20e9aaf746d2ff,0x4ad0934c090e26301c60287121b5a39083df018941990cb4243df46850d15cd085]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 906 4639 [0x3df7ea4b802b61df1002c61233d1f3d37731448cb47ca098e504f7d889d06d0c673938af48b30bfa17ff62424578232d40691ea8907afb04a24638f41047ea082d5230c285d447a9156482a505229c51dcf7a043b8a5d278cb4244c8a0943448e944480055c5e66d6048996312488b0bfa5ec42f60802d61dd6917e0055c1d14,0x4673c47a6ee60055c6ee6c71486a31f9dd0967a84084647c74f50ef88bd40fc43b1233c12e00adbd8ef820055c2469a3e51232de84d19df00fc16906feed5d101a0268c525f3c0c3c201bf02040fc1117f8817522b50f7aa6ede1246d9235c26bc5efd7d97002fc00b1801bf06ed6567a6ee6450388c8fa77d19a81f9448d32,0xac217b114f415ad701570ad04aa4779238c53df4051c6ba302f3b57ec48f324778a0981581006bc5a7a91d648e721754ec006bcad425238c0af406bc0604e0523113a4612c99e30a5edec258f34603f981110848ab4424072e03f99631268c8fa288b5448df24286303f08ce788f7dfa8efdfa823192e81582004ec47d0246f9,0x8e611201af24898b7d01d6224959249c17c01af2021b063b631d724759239c924918491f2491b0922e4057b91cc06c06035e49226016b25244c2481923fc2ac2bdd5fa4878a24859241c509c75814592481923fc8854016b2423fe8c0cc7b688e57e91f6048f718e24504232bf10a568a108a7a11881d55a479848900ab805,0x80336121ae9266004ec91d648e720be6eee7608e89c71d2d2b9a518e2ba149e82048424998a22d124bc0900cd8013b20f5288102512145a848eca20404400cd84080d55a497849e823980442d9a5002161035668564808e618c2747016b080473023a22d109284047308602d649256492724a48982f9a1f54acd09c606e10271,0x3187334210bd9ae8422d31ca3102055a685e4811ce18c271404738b445fe92968035615e926e0e71121b173893a57bc600f7a9fd28ea28200276377b2b29c4108a0]) (by decide+kernel)
def stopd8_47:=stops 5 [0xc0d1fc45d5f1d55fc6b424d7dc0b7f]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 21 1015 [0x28c48b4a53bc7f19bfa4667c232d0]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))++((stopd8_6++(stopd8_7++stopd8_8))++(stopd8_9++(stopd8_10++stopd8_11))))++(((stopd8_12++(stopd8_13++stopd8_14))++(stopd8_15++(stopd8_16++stopd8_17)))++((stopd8_18++(stopd8_19++stopd8_20))++(stopd8_21++(stopd8_22++stopd8_23)))))++((((stopd8_24++(stopd8_25++stopd8_26))++(stopd8_27++(stopd8_28++stopd8_29)))++((stopd8_30++(stopd8_31++stopd8_32))++(stopd8_33++(stopd8_34++stopd8_35))))++(((stopd8_36++(stopd8_37++stopd8_38))++(stopd8_39++(stopd8_40++stopd8_41)))++((stopd8_42++(stopd8_43++stopd8_44))++(stopd8_45++(stopd8_46++stopd8_47))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5))) (LA (LA stopl8_6 (LA stopl8_7 stopl8_8)) (LA stopl8_9 (LA stopl8_10 stopl8_11)))) (LA (LA (LA stopl8_12 (LA stopl8_13 stopl8_14)) (LA stopl8_15 (LA stopl8_16 stopl8_17))) (LA (LA stopl8_18 (LA stopl8_19 stopl8_20)) (LA stopl8_21 (LA stopl8_22 stopl8_23))))) (LA (LA (LA (LA stopl8_24 (LA stopl8_25 stopl8_26)) (LA stopl8_27 (LA stopl8_28 stopl8_29))) (LA (LA stopl8_30 (LA stopl8_31 stopl8_32)) (LA stopl8_33 (LA stopl8_34 stopl8_35)))) (LA (LA (LA stopl8_36 (LA stopl8_37 stopl8_38)) (LA stopl8_39 (LA stopl8_40 stopl8_41))) (LA (LA stopl8_42 (LA stopl8_43 stopl8_44)) (LA stopl8_45 (LA stopl8_46 stopl8_47))))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 1012 0xffffffff 0x100000000 (ofL [0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001,0x1000000010,0x10000000100,0x100000001000,0x1000000010000,0x10000000100000,0x100000001000000,0x10000000,0x100000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,15]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 64 [0x790423c428899012685fe62a5f485c12b86848552119868535522bc868325520ba868345522bb83040081030c05a811b03ce0590f20847889901204049a244c48e918228400810285904214404bf84ea56441197d5750e8a1c8c49e982a1a3018c98261c8c2ba98221a1638c981e3fc654fd]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1788 1015 [0x114f4a0eb9412cd1a3a63a568a3c6aa10e87f4a02a2108230d94647e812b99445a526633f50857e3da64d0fe9b4217e41070105915396e4f4ef6a3908c0e0817c9e971d52c624d15f8e22dc97157d368f45928b25c1548cacab51ca2114c99158e1c1476154213ea2daabc61b0105c39441c47a0fb31cb727a28a0e563abc477,0x665ed5f567d8633439881c9ee5190e1d9f21c39447188e038e0ea65b30d125ff5f56405f238e51dcdac82f943198eee090838fb167e65dfd159017ca046c71e532d379fa1a3ba17c8bc57e396e4373e9b04812821fd1dba81b108c679783b750dc9e9e654361b69c611ccfe681c9e943d521d6715f91df1ca50d50dcfa6d6459,0xde6cea7304b4742a6609b2d4327a190457b9cf87101ca339e0fb05021ce67919c96615cc76833439a3cd2e66b754ef91237958ca39897314668e6f5399acd5070e850f31919e7dc88a3acf68d334e73290f34c7cd1bb2d65e65120d09ff21b1dc5cf11ee4148c679c2cd0b27b94b21f13c9b90e5114626723fc7043968ea9cdc,0x2aaedea8e42b932e99b731fe44cb6a525ea5ab899854cb6a1cf63f0e5106e4394f7d81c63071c1c94c9e8944ff45a81c97abe4f44fcd0aa1ce02a6af5c871467b532ae02665533ca873d11145cf08c410f32d3d0418e60b8cc5cf2d0c9e9467b43eca99e4f4a0b1cc5cf11ee411203fd56632cc42434d9ea19116e47d289057c,0x85737450669f31107772d9a8854d644d1f44d8df951f5d77f66446507292afa61acd0e669e9ced6d452557704808d1a6e990cca668f342772bcae4b4367a25114b723b8926c9fa64f34599e9bbd4a71c96870103d06699cf43725e55288b48ff2084b11d2d0e867fb320097b1c8fc37264f443f9411f41333ae408e61b2ebf33,0xe7a48c3528d8876712682bc45b936aa869b41b164a2c9b455232b2ad0c99494366c9503877747f4c994a35eabc61b01107411f9673d00e1c41b04a203b394360d388b7271f5116a6089099f9e6190d2d3dc807483820a114679a71f508660719374a4ed2869bf8da871566bdc92e5eab33afa9c5543e7cc4a08e4c8a77b6eb29,0x8fca39e8ef9286d166e3338ba892bc42ee86c143ace1d1d647732af29c3d437268d536b22c88a1b384ae508b3468e86d707577140febdc997438737da884208c365183fa125ccf4372823f28f92d0d92cd4660fe9021083a382bc1b4c9a1cf6aa6d028394b728a1b178e43873d1dca71c8b2823f2cf93d1dc40736236da82af,0xb3d3c8a9449df2246f280d2d33de4cf1aa5733399ccd3e6ab35b98e5df206fe436cd3acca4bcd33f346fa510cf931c09e69730487a81d671ca6697303733334c7ae7d11590422f91793ed4be65ae730dc9bc717c87b940ee6d5e2103931c5f21ee45e0ee2bcb721b91dcdfb106e55fd51c870e7a3b897cd463040d86da09083a,0xea108a0a1c872b9e4dc8710823253339fa79954ef91237928911f89333d4f99e55472ef902f70a10559a61994799bb0732d9d9d3cec678b3d19eecd47fea04644387b333c19888eaac81c3d0d19f27af50449336d985dcc1106c77040e517b100e388f3156635ce3dde622894682219f27a95f4a0a108104c870ecf90e1d083f,0xe5114481ff1c451d2d2de665ccdf9c7fbcd9c7fc86c453d5a86440fe55573]) (by decide+kernel)
def stopd9_1:=stops 64 [0xcf4182fea11fdc021643c820973c40c506e2099012e4049a244c48c1002444bc8590f208478899012ff710d22ea8be969857b0e5423545570d105d44c170e5419b4682ccffa812a9f5820042c821014c5fc5447e1d25f1df03ba08840988049a244c48e91822840081029112f21654ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 2152 1191 [0x926f4523c28b61433338a0984ffc27ae13d31e5d53b8a45848d8a4392304ebc1635139f239bc4e3c797542906147f0a3d851dc842556174c51cc6c51bc228eb3da097d9096d8a652e9a37b8a961508c47a28d6173c41b146702d19e809cd84251dc45114423b94140f09e783d0d14631b45436096899984bbd925e20d8ee3694,0x21dc41384667c04cfc5a1b04141e8a6b91c363b89d185cf2d014d306fd885cf046325c43b8095b8533c1b102107a2996173c41b14c70250500c27be04ecc2121a79953d14c306c052fc368460a2f850dcce27b604b474321a79753d14bb06c052dc08a362966114af0a55840a538528c519cf104667c14293e149b0a4b84fac2,0x6859f577054dc2a664854bc2a5610a93815232151f0a8d8545c1b9f89d59df5ca821513204a201150f22b1a868a858f401375a8ac6aee1182ee9537510541c814e7234540c0a7f9d1c7568a004dc8978e87a29f634a6eaee214f71414f30a7783d1dc54e5a29d63d3ff29c405dc40968a738538c8114df0a6d811ff9e95b544a,0xcde0a99bbea822ade156b029ce40a89ad053fce8a7b8538c7755118c11543168a9780253029e614df20d15671ef2ccc7156300aab8365a0467a0423f153f0026e054ac0c9575662abe2d1d14ef0a6dbd8fcc710556c2aae25eae2aa648102068a9d8ffc4549c00ddb3f150f0a7dbb662a9e3d10552c2a8e48550c2a7e0f454ec,0xb9642b8e15c30adf856ec2b6e959a3a1ab461a6c11b11102b6642b5eb680bfa71715d9c101ba715ab0ad38f4568c2b4612820acf8566ccf4e50d8ee25044ecc2a9610a9b8025f168a81843388f4565c22d15930209bd0ac78562c77d515870ac1bd84e83794679a8dc55fc2af60555c9d92e5e2aa610455dc2ae613af0aa385f,0xe3680de0280584c2b5e288a1b116a0de22c2e15a72f6242129c56979d4f458ac20b138588c090461a06f1cb4587c09ff86c37d286e9c5c5767034a0b0d8585c8568c6d538b80b098583caece743515a3082c160581c8580c842bfe15fb08afb857cc6c57bc2bd6e86a2bce15e30aef8576c2baeb4574cbd15b77ff2b342b9e42,0xb3d99ca1ba72d16771e8b39841210204459bc2cd634aeea06d141672bba868bf9e8b338361b6fb108630586c2b56016630b2f834367275450dd38b8eb381a2cb6369dc69ca72753d16570a165308593c02c9616471c9d411ba74ad142fe843a686ce4ea2c8640aed97a3a0b1f858ec69c9d416332041402ee163702c66282c5,0x17a16ef2b8b7585b9c02d7642d061538b35858ec2dc616df1ecacc4410442db616d7080b198896a1b14084105b4c08b6785b2c8da16c70b6199c5afc2d763442d6e578b17877005dc6fd82d6605abc513ba05aac2d4e16a30b4f8a7169b082d2e1082022d26041168f0b45b5e2d0e16831a521ca8b298b47715f71e9b288167f,0x58afd0b3d8d86a22e5e172b0b9390902bb67456bc8d17233388a3a5a47e20866856fcafe9ce54566c85c7c83e2dd6f70d171b0b8b8d5ea2d3e25e02b763d01713029085e8bf04170f2bfb8b73805afc85a1c242cde163f1e8adb8d1447c5e5380b8585c1caece916e70b8185bfc228140a23e22816fb0b7b867116f30b73911f,0xb538a0b47b3e025e167f1abd4451d67b50fe7a62b86f7f4daea2b3e17670bb1906c5d7d9fe79abd4d86a2e760170b0badb58a0da175714117537bb3822e9e5e8b09845d2c2e8e17436b34756c3508c142e76d5ea8a0a173f00b7b83758b9fb0d45c173b02e3e6715f5ad86a68b9b908146c5ccc85b5c2d860159b02d464510b4,0x179b0bcb900873c17447c5e22f26178f0b8585bdc0bc585e1c6b6716f308362f0616cf0b6590b49854e2efe177b168e86f16230afd84108c408ae7b9e1b015f71e822288484d83cf015cb1e80bbb81176b02e1e16ef078b558979e8ae3842ee6361a88b45dbc221abd79e22c450ef42ed605cec856b572fc116db0b6380567c0,0xf417e70910427b1517e312f49ff8bef93f05f6dec545f5c2fa64795511c3d4a1a94ffd8a81ab42f9e17cb0be38f51ec5417c3244631168b2591e8b0582333e1b100b298b4108c1017bf0bdd842d2e1210b2399cb405edc1b3d160704673cf4580c5191f1dfd82da618c16270aff805ecc2f5e0d0d8bd590a362f4e117a30bcf8,0x67678309618234bcf507d5c78c238a23d46883086483f8b4f8484307e183b0c1b860cc210c17860ac304e18230bf985fbc2f9e17cb213b992540607c30360605c3026b410d9b35434770603c301642f8e2d1807069c3d71ddc04f4600c20bffb82a8bfd85fdc6a4049d6f03562fe617ef14f4d408009384705525e2fd6366a88,0x23a5a025ee92a33c622c310e43fed7512de8620c0c2b8397830561fcf54b1efc42d4e187f0c3d804bc749523f1857030ee18730fe3ea74451208687f2bfecea99e30ae1fc3004dc30de061ac20c0d818670c31874b6bfecea85084868c2f8616c189ce56bfeceacf0615c23096978c138f501cb3b3a8b51a3f3d185319f8c278,0x75818e7091a31c60637c201198636c5a220c6b9231a618870c2d8460dc010f8633c6f4319640c63848850bf8c618de0c5f8087c8ffea1a0119818bb3a0c5bad48c351bc087c316618af081ab18330c058050043e062ac93788465a314e0094c314619c620c305e3d42b0f16ab0c4f8a22d04189b248fc625c09447a31260623c,0x276a8280418b7069402332276aa3d190f5a2fee17d32276abb8b5782310c858025f0c838640c08460c1f8603c08c12a22d41bc18ff0c7d863dc0fb063cc0c77916fe9543116185f4bc60ec49750de20c]) (by decide+kernel)
def stopd9_2:=stops 64 [0xf208428899012685fc20cd2fa62a0734fefdddfdfdcd605fdfbb7fbfbc0348e1a0e146b81fe69b27d60bfa847f7008590f208478899012fe6992fafbc214fefbdf01a7160024d122624608012225e42c8790423c44c8097f6412abea5984b107320784192874f1832052cfe1ca3f685f2b77f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 2215 1604 [0x1081484364e1016c8af4750101615ec11126e415e2b402331ee4dfb116e4c7141b142c80e0ec968824e83870d80e0e112c4c9665b33d9a125cd566cf3759a9d9d7ccd06533be4387509f264b335999408334b9aecdae61c3c5ce766680826262aee280a91345b3110107e43b2f8d9cfcd09dc083f021b01a5c1a90fb3591f477,0xab04058f1a8e4b80b1e19f285b188361a7a9128912e2380a66c8ce1a904f47053301ab100a6641b88c401bf847bec48a421dd070e14fa997d51f92ab2efa18c3668ee7c7510faf286c55eefa48c3528d8876712682bcb723b9ee4d820408cb5a27b90232c251228223a8dabc5c759c49ab23b9957883406971ee401771b10459,0x6a1fc712a8f3f7f4054b21b50e8379cff3c04fb0086e24c45121a2ce3f80e527437219b1d485cf05c41304fb00cb043721090d0c5cf04370b99093103140a4210884d211528b132bf1e4d9c10dd91408a1d351bcb388a3a5a47e21bdaa399cbf4052320d55910fabf70d329013eca992f04de620d869ea5ae8163c21a8bf7781,0x739e3192e1b68c347728c41c4d188361a36809ae48d8994026b8c83ec1424a0b9a27a3826b83881b38804d720da46200aac22df620de51221b0e792e3184e1a53d0d8839e08c6138841a1b04d02b0fd4c3448086e0d824bcf51e620d868da5079f9f409f619625fbbc722a6203040a353486d4a2239cb012f13cc04fb08a3acf,0x8242041c41c0e68070e280db617f3dcda803873b86448509ca6541c3873403335a6eeb2b221006661dc69d5a285fd19465d353b8199b28259af72077732f0e68066614c3bb81c127701c72dc869fffaee090838717706bf64387b72bd44fff64ea5590e1d8ea9a035f9dca218c2708ccf88a1a1b0170e202f98ee510841a1b02,0xacd0a33b4759ba02918f67e71f9941fc4e3c34383fe7ccb5c663384dccf432094ca1119578f84ca11cca1acd1e6af36d989ecbcc049ca9ca075714b2687d72250501c97ac926232ae1ca4a609f8a9c9666f3479aecd00ae4f5d0a8a108c81c38840797870459bd9e43887405158fe68330de5dca0a0e813269266987b403873b,0x9aacc0de2a73eeb91de7692f376b676f3154c359a1cc3fe665b37319cf716620e47e22dc820349908012f08b10e28b7ac949a97ad6afdf824cfbe60349811b676923374054b1eddcc3809790349848fe130279e43758873d1d0e3f8083338110698feabf117902398687d6abf066733cc889cbc57d620e633d79d7e0333810e4,0x3753f5321c39a1ccacd2d5b438700e4d5191f9b11645212a00e2204115d1c29660afb43873d04f26d06508b438895e0e4d9443bfb1de622dc1986bcf76683781c1286a8cd7d8917cd1672f0759816ba9cb76e61bc06db09932246a41c392ccee6201d9e60295b245cedcb99bc0381ca22820a0e83349981cd72f399a3cca0753,0x55208023301edca13e6bdc81d3947008cc119ff3120177657dcff66841bc616a6c052c8b22268420e8e1ef3057da036d953d4d6e66c59165003f60c94e4d3e61cb4770ed986c3725b09a8cc0e16a28c1fc0de41c72d004dc1b90d83ffa532088ae838e7ec0e1d066838a57a2d1007960a03931cced29932070e0703932f61301,0x4d9900e241c5e0afb4c9a1cf726ca64ca0e2036d8a304de55385bd6d34d130e219f6074085e83da1c16454e3b8bf9ee44e315e36ceb668093b43850d4d804665d999281c44f544ad15e60b2ce9662007ec1c770d80466281cc8709668bd726507b4387008cc1184854a64a1bcda2d164320e43990233643457f1322c82919482,0xe398e43abb4489448970501db85203968b21c38098237835c142b8655b2601db8087aac4c77c891bc995574ebece4c4fc9e68e076e3721d091bb34facd5b94710e69466524669a798688aeeabae6afe80786206a29ff97ef92d0e02378a28d99ef3cc45b90411442c8811039a03b18cbbdbecc8221c5e2404f9ad05d986dbccf,0x1c815cc365e502a999f9b445796080553144231f9c9528f6d4a4bd9c0553076b9bdce8e78b33dc9eb68e81d12cbea994371667a47d441c03b716864140820710bf050ae64f4d588096a86f30dbabc95f61fcc012724cc046f0db34f73297734e8cc4d0b42a4557dfd0126c4b5497011bc201cb403b76a6ac37943be4d47072bd,0x428192c8729de3a62a5ab88064b088fe75d65be95f70192cfb38d9dacf5e67a4d54743a0192c5aa9810cf32cd74110f68224c4]) (by decide+kernel)
def stopd9_3:=stops 64 [0xd1590010f20844c80ae211580f102e602a4024d12262474bfbf7b0450bfbf78040814889790b21e4108f10a2264049a17fb8d97d77edfee10875b27e62e1a2596c8d0e1b6468845b234182d9093419f830400106829e15f40b21e4108f113104182462474bfb05bd42fefde012225e34ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 2237 1959 [0xe0968201c398ccf66b335d9803f64ef929947ad40deff5413cce06600fd8a1996b3216a1a46d4aba804862cea0703820422820a0e63343981cd3a4ed3d311e6ac01fb277c884de42a6a23887554eca84bdf5a80b3803f623e668b8d5240548fada3a51884df313eced66226aa51012153d2d4228810e7bfcede604dd4f4321b,0xe3e531156cc049c03038439e9a91147410dd31f6200f0c9f8265b22723911474b43c9a693f1c9e990c3809969b989698c673f16643d4f4a9a8c64b86c770202b92d296986404394779d9810950d0c969e94b528294e6db3040880560ba80b38116e0d017dc00fd8a3bdbecb5be6080d43484a92f529aa00fd838ee1bca32b219,0x43602938b40ee6073477485f224332d0191c1b9c7774518cec985b33d987e43723a24036f8404bc858745bd0729ee5d5ac3efc4190012f00dbe0149c511e86e4464747f4bd80c764017b84032386bf05ac8687155f831d99f90e7a29ba07ac063b190763f18c48a319f283fa9c7e43438efb0049c0c0e0126c3dfdbcc89e990,0x11e864386e45efa0e1c0e1d00c4e02a106fb11b0e210f7c881ca23d0d884119314224b3379b3a13b8110e0d96a9ccf4503a6094b4045b0ee24f3399b39ee4a7f79880bee10086410e2ca320a37809b640155834045b14270090c2208070146f41c5344d22cc04db190744630a8104a0e41061394c8e64b31339a1ccd13b80e46,0x884476d0e2f4019b8578ee1b93dc9b4cf10e52d1dd085e21c4f7253a4d512990405f70ee021c41d08d86a01a5c5121aa678b2516406970da2ee1a193290d88069701e5f9411cd7a24069704621068461b08c05f70b231821c34361181e5f92d1dc3738e03ec361be9941ef9470dc8b27a1186c06271441b1643945940c4eb477,0xcba024d84573108f6ee620de41f62038892676810f61091a5109bf5b722413ccc990e1c399321c3870e066e68c77368d8066e32b2cf4ef95947116628dc82f0e83a033726399bf438871773611828230ab2cf9745786d0eb3871cabc772599ccd2e6e7336280ab2b22215e876d0e8e02019b8578efe999ccf5b666d08a0acac8,0xa7b92e8e024d8451d2d00f0d49860a5cd9e6df329ebcce066024d8451226872d5db9fba011bcb6d51fd146f220710fd03c302108152e2901e190a28e968b21c3849824d84971193264344c03c31298b1d4a30d379a9cd6e653ff659a3b6cc03c30681c508559cd32f0cde445121a13f3e26a60cf267e8076e582a8cebf7c99b4,0x4ccf7d67ef32d106c773d750809ef80bfe10860b1c86e5d17be0bfe67a7414d01eb9782ff9dc10d8247e86325ececb38598026e017fc3b86c8fc2be78f33567efacfde6e8da071932f9fb993438eaeccb4a3112150399d7964c34cda65d00f0c1b1dd4e600d1847bc73106f208a0502388712fc132bdf25262024d913ccd15b6,0x48677043620587aba8e12f0359dbe727317f0090c3b86cbf99a6ccd3d33f99ba5a2017dc51076d996811f518c411820c8cc4119effbcca7a1b420e7a046c7793988233df3d0c86f249f265733f9a5cc3723adb32d28c456d4085b73d0bc897eef32ead619410216c20fe32fdf28e8362042d83725a1b1dd9e70f31010b6b19e,0xdc504a21b4129e990ccc66773406688743c5ccb4a3041f63ac330d0090c1c360c4cc016f03eb320aa455441b1dc146472190e08c982fb9d304465dc98cd066a33559804863253280de06bcce7675f3b998e0cc02430f955ddd0d59f6cc37ee648d401fb31b5141b3280243191d41bd08a7be203fb2d040e69da6e91cc439868e,0xfe082029dc147c1ed3d64f28051f3b8a0372023be3968026e0dcfaee020a040dca7705b32f5130137741510e1ca39e6eb6873405b33bbc60da183317b10ee08385fcca3b8467a602218c97c198ee119ef90950c86c3d300e2e7821ca20b998ee5106864361efa102ccd9e602fbbd88024311cc9661c451b3b59e3cf467b33017,0x4f32cd74114a2b9b410a620e42530d140a7667e6d15e58830daa014ec905736fa64f33dee2b1f82024e141a23dfdbc45757298b566080b062808de34f4ee6024e0160c01cb55ba61cf44871289f822580e5a64133527e22babc8b0e61c4fc044b1403b7073134926c99e90cc4a21080eb251dc54e5a2fe7b91014ee20147c5a2,0x141c86cb72208c015b1e88363b8207038204201407d60f8993cdd0e24b3104388de201f5810cae401fb7b2d3999ecc4428193c228b78a9daa5abf7e20c4aa8064f22b999ccf51e63f87403278b4d305]) (by decide+kernel)
def stopd9_4:=stops 64 [0x2225e42c8790423c5fdfeca2fefee992820baa04c82470104ba024d122624608010b2085fdfedfdc16844b5183e1cd0576983a1a0f3d098363f943df4265ed2e47f489fb04008590f2084788990104ea11c8319096e15fc24281871fdd27ec11420040815fe227e590f20847885113202acff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 2225 1249 [0xcc1b411d78d23ab11d39046338220d8ee7a11d18411cf88e6c1ea4600ad8a1a5a472e3ff1083651dc14b196e02318241561dbf0901271a4726071cb48e3c7fe836201272f435eaffe0847161791c396bd508e0c46fe237b1691bb92308dcc11b7adc4236b08246ce2363143441048d7c7a6bd520a70edd8a83646b6121b94ffd,0x921023b867745d3528250d453d77114239f11b3bd48ce78691fb801370841b28ee5a11f9823ef11f58046331c74b4661c025e167f3391f3858e009b8348f8c8362012f0fa8a25e91ef8743a91ed88f5c47a6237b11e78d23cb11e388f0c2477e104a5a47362363082091dd8f4d0ea541b23b70e968cc1859ed9afcf41df2888e,0x28c67243314379e921783651dcb40d10823ef11e3ad23730c62002d7000ad8379e9215836016b810909c48460907c4836120905c2094b4d23fb1bfe5a92098903c11bd87d240b11f588f0d691d18236f5b9a2112038bea9f2d4a8364806082bce83b8eb4486e4c3a9bc2310827a47fe39e088363b82318247f6079c8efc091b5,0x6544920c6d7a3a248fe247b0bb9b2823189048eef62091cc48decf94362a72d246b1e92338662a8ba38c3622262a892318917d9f286c50b922d9236038e5a48ae0d24537aee21227814845c912c250f52447169221834de38b921f83490ec81dcf4d8482e0488fcc47bed7921b848bda929d4772c50d77040b5e8b734441662d,0x68e92378917c7a487e8fca20d24db126b904667cf4420d8212699a3092ac48fe1c72d24cf7b106cf4424cb07ffbed424c712618b4124bf2c7092ecae50d137da86c92dc7a9f9bed4929c48f6024b323693d243b09424af03692558929c8a4a950928c6924f8926c7a492e36200cdc4d951249333c974491e1469245824870a53,0xa26ffbaa4a2e2513049865e92878976925f84104942c5e54de7dd502507236824af5a12439d286f245b122584101e4976f52333e0928188fc45114360849fe52c10c60968e92398918c127d8012f6391f86927b903fa0dfa049e624ef01275908026e4b7ca8927380930c1a2b1ca5aa5ab89be543649c63dafcdf2a049be46d1,0xb39d1df30ef784edc6fbec45a4a9e254f12a58c710115a629531c4952d8e7a3b8863821dfd15782638b92a3bda8c362208129b9128f8946c2093fc49d6b4950c4a7e24d3126584253b177529ea9249803371083891dc489e772537141045a491618ccf88f494cc2286c10252f129597dd525271291810947c4a360474094679,0x5cf47c7257f168ee0fa20d0d822d258b18e2090202812821be92c3922aea842d610671f4abaa1a2fe7a009b8361b68c6244a9e105129c57bced4953c25112c1877c729ced4f4512bf8412bd895dc895cce84ade256b73b525677b4e5a4ac642fe12b1874dc72d255f2004dc12af874254b012ad8955c7a11a9b9da9506c954c1,0x983c4c16f42607078ffa2603012db837592ff897fc4b3e25fb12fb8b474e4ab8e841a0cb254711ffa8289ea17892f9924bde3d25eb12f38a7125e312ef8976c4bae0255b12e98973d8e42de1df712e5825c77a212e1896fc4b7625b72496cc4b5e096ac4b4e0968c4b3e284b0e255712cd8965c6388a25930465382258f046ae,0x8931b90085814ffeb3fc96ac6bc425a4ac61206891f1794e224c6e104b864932db59fe4cae265308af4993c8992c4c8e0990c4c7e4217931d898dc4c6e044c66262f04b6e0261b6b764b4e258f034e093158989c5a3a01798494e4c46261f0a01261b04bfe25a3024abe3d7aa21730ff878ce4bf1c4404b86126171309912ff8,0x53620842112e97e5548268f134586710268704d0602673133f82dc1099ecae4cee099cc925c7125b88d7c7e5508b6c50782c226c44cde102404f0c1135099ac27e46b63f2a84cce085dc13318477ec2121a884adbf4484608212b99d08cf4095fc5a0946225937b095bc4ad62d0265f14f498ec511692b384523e7a00d184117,0x553d13bf089448971006fe049b2c3393639209e01bf901ab04972c01bf8a2126c3021b45123935f84fc037f089aec4d6e0839869f955208ffc9acc13579135589a9c9f8068626a312f0d8690b54a4fc0d0c06ac5f3c2f96100686099bc91042080934f90a269b134b99c267f7e553408b7c2f86222a2bc12d269308f06a1a7b7,0x2273b139b89ccc4e5e272b1393826fb084827230a9c9c7c4e363d109c5c138989bed8e45c621830f8b8784c4dae4933989c3c7ffe84e162707024e06144dfe026fb215744cfe1b070b738c726f71379809bbc1a9289ff7d509bac4dce25e137189b5c28449b7cae4db626d70277d51e0f04d8648278e4fc13bea8136989b3c7e,0x9dec1397b92a939589cbc4e56259f07a88d8dfcd42198693c781a6647e4d2e13cb2bfa8278b13c38b409e0c4efe564ef6272713938ff2a4eee277304ede34276b271c861c3e36489b6c8978ce4cee1b0b2b16eb13b3837d41448fa17a2763249d7c4eb626fb14e7fe2810502904eae275313a789d2c9274713a189cfc2088f82,0x140580d280721cd58a28e968140189ffc13fd89ccc4e6640cf307f269b2b93fb8fff1ca7f3527f313f784249fac1bea27e70827e313ef9209f6c213eb97a849f4c4f9efe6b6a578b53501c19276b527cb13e38413e1827bf0e84f76b49edc7a89ecdfcd49ebc4f56421213d389e8c693cf89e6c1e384f2eff2a4f26279713c98,0x34628530689c718c274509e0df4044504d7a414258a11c5086282316941f84507628370824ff6279713c98273b7af52737139d89cdc4b46f492ec11b3bfca90c587c7c9136f912f19c99ec361e05bbc279e21ea1419b5d14178ff2a7a7455282b14139036a01bb0941192b4281f2281b14281724a04c25fcd49e5c4f26280f,0x145b8a2cc515e414558a29c5146289f144dad289714498a23c5116288714236b218c2747c727e7141797fe84245e94124c2883143f8a1ec50ee28735a50de0a1ac50ce2863142f805e50b62857]) (by decide+kernel)
def stopd9_5:=stops 64 [0x3fb804889790b21e4108f0a23423e510b343427251042c3568a2611858700934489891d23045080102050b2085fdfedfdca2643e10b221a1e34c810e1af099308434432837e9901268901238087f51c041da8e020a147011c46890246a92624748c17f7f750bfbfb80204102ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 3085 2545 [0x76b94819589a228ff0039e2d3d006ec015d828fb3a147bad0052c51e6114778a3ac518e4510e4f285f00e78a39c51c628df1e881ab1379a2cc88aab701cf146d80a35c51a6118ea864d95564acf2daa45bcc27a6110a70ad74a9d238a8f888bd0519e28cb1686518e65994618f44945f8a2ec01e5911f17d381ab6599ee4a71,0x6314af84a56c52ae128ef01e58a3ac52a60052c8a53c529601cf09e80576294717cc0a50c527e4da5276293714458052c50c601cf14998a4bc24a4ade94938a0dc4ffeb4c9666f302f322ccc2a80a5916a80e78a48c523e0a46c522e4e2ac6558dac5159aab35d473986f4d1cc554c27ae118b085591ff94898a43c148584a29,0x37e29bb229b714d9914d78a6ac534eb4a68c511e450ce450762803526473108ad40f2cc5d669ac0ce86627b64215e299f00e3a9d00e78a3bc51d6299b14cb8a64c14c78298b7a22b5d2a748e2a3e222f1451d2d0ca61c00e38a60c51de28eb31cd11f17881ab63982297f034e24a5ec52ee3d282b0a12973052de296b14b3829,0x962a1715098ffc2a0f7a54162a0715018352914ff847fe9053f629f716eb8147981134e229f314f785639aea9fb3d3ff29c514f5b5ca79cac4135e094f18a77c5a53064944993ca1ac080603569210f556e080618aa864d155686704f7c2216629db1e808060d0138c5a00dd8400e7829d77a53a629cf14e5835214e3829c305,0x26bc40a4d6854560a8ec546e12a3314f4a8bc08201058a8ac80a4c14d18293b149b816e6c3314079629a320be6544e482512e0a1bc0526283f089886b3419a1ccd4026bd0d668735b9f6cfe664354d7114a814984225e338151183673a89f195c42dc00b96ffc42a1f0bc05cb150d8b44530e4ac74ac3f6080b9658c4734500b,0xa15338a98c6ca97c9bd5d99eb965522dee155709f58463c217e47fe54b62a57054a611ae201058013f1527801bb168549674a8ec546e64ca69c8a26c9e50e601bb14738a38c80d59fcfde6adc06ec548e0d2a430547e57719a67e627ceb62176f60947b834a015d9014984d33d012ec8419b0cc216a014984361b68c62402228,0x9d989f795c430c555e0066c255560c082c900a4c54560d5e95539280f2c8a6ac0a1450565ea2aa3211aad94a862553e4ee55364154b8aa4c551e2a8b15438aa0c8013f22a7f00dd8a92c041674013f229f700dd8a9ec046e4894658a27c027e28770953b8065c54e628233a4333f9a4212a60d404fc89d406ecee54de454d641,0x446a936a933572baf115fe6a2df6155b09f98464c218e2adb156b8066c55a60082c00dd8a92c84a33c28138c559e487d33502838ab2dea4558e11a558636e822abf003362abb08955b8aacc15259d45456d710a6ac14a18a4fc9599afcd145184a1ec2508609304ce67733d999ccf66b33eb9facc83a822255020b37cdfe7273,0xc71882aeb09fa375027f60da8e669440d5025192f6700b6c50094c012f8361b686b8826bc12ab715598b4a6bc928ab27944180b6c06ace67e734db816d95e5e86713f75b10cb15738f402db14029300376281714e98a73c55c60d4a4156f82a1b229fb229e314ef8a3ec8a33c514e450fe0a12c508e14d7a67735f984154c0aa,0x65e48c47271ffc032f15878ac2c7a54162a07158384fd282b030255ee00cec055a62aff16a2a1f0820a6dc2f294f147f905166fff1f9c9f4c26a42f43ff43ea019d8231084fc3653de9157d81455ee13ff8067642155d8a93c6bc52019d82af315558abbc2545e42451ca6cc529610a2bdffe39ae4f9e10d4bd9e9ffa21500ce,0x695178ffca7fc8e53ce29c314ad8a55c520610566e2b3320acbc565648688516efff1c564fb60a0bc15938ac8decf42febff80aeef620ac7c27f41d46309c0cbc8630a6fc2f29532440f393eb84290065e08c47f7fbff957b8032f0154f8ac6dafb4f500d18ac5c5626427e1b01ffc2af7200cbc557e35e53764ac74ac3f6080,0x5e8211856ce2b6304c351c725e56be041b29e88ffe8ad3c0a2822015ec851474b44729eb14e38a58c52be29072c75ae1fb04057b24623938ffe569e40af6f42b5b0a2a9f08a136855a62aab0bc451208827e722b576bfa56a6282e4542b4f015a7902bb97fe28ac0c55f640aee42156f8a9fc09056962b4715a182b3f159d923,0xaa09e64572641a1b2b8f2635765fae535e1ebfbd45c1c27f6119b7a284204a2515c590c3d434ae1caf8e5a57062b832ecdae656d62b5f7a295a8167a59f1c56805760d86fa2bc4710812b7f18e2e56f60d6d9a12655fe2a7a2bc12d2b770202878f434da288a0899d40660a8931c2b730c3d42b6f5b98aa8e2471c672b6b36cc,0xaf9cd33f4087f086c36d18c487d88424415f1b1c0af7c1b31555c1115c1804f315c19a6608bd482bdb63a615765eae51548b858af5c3b857a6cfca0279804e30579e363bfa8af2c20af1c57864e8577e0aeede95db813cc046e2bb31a00dd812ba315d78aeac574e12ba3639695cf90026e0ae7c3a57362b972ecdae65f57d43,0x3a01d58adec47fea045e14eb1caf8c57164b3cfbe658561186a92ed71cb09c584619e61a5736fb9960fbd0b06c582e0b04c581e19e7ec2c0b1603816395f38ae5c508ba9e896018af2c5a57fe1282f2bfb0ffe0a1b5c7e7a3506cf4500a4a0f3d1d15fb8065f67e5a57e63ff0afbc6c77f7d810fe2beb06804a658fec4009b84,0xdcc01298f401bb142beb5a15d39d0073c056fe0d49ae58ae2c5300366a7126a01b325618cb327f2c4f14e6a391f17aa72857b62ba3062965994bd8b12c20586e2c130c2d622ae4f505c3d8e088a2448b0dc8b11c5886034b0fc261e560944573e00e7c08b9e65876f4508489161b8b0dc581e409a9834b0ccaf8e0eeccb0bc5a,0x518b27c59360d35e2012cc8515d78aeac219c34b44011b8f5220a4592e2c93001b610356c7329cd4723e2f29c451d0ed481e598e68b23c0d3893d2c8b145f8b21c28f4b20c58fe0b1ec25163bb5cb1ccad1a58de00dcc58ae46e8b1ac58ce3d1da0356582e56e06e62c630162f8b16c230950d4b9557935509ff8d7657f62d00,0x3965d82cab1639958842434a17b5431859ae0049d41544b00c2c702bbf2b516698b33c7fe217a164b81257f616658b31c16619165f835257fe071cb4aeec088147fe877f4b2ec50b1bdec2cb71659863071cb4aedc08ffcf4442caf6b89655804b30592610042c06acb06c906dc12ccc1d65baab8a018d3fcb29c08096611e96,0xd4501c221a61403462d1b22d171689840a00bcc5a1e2d0f223e2f12d0b168383f99e967b8b40c59fe2cfb6b2cf71611811679801bf539696778b3bcaf31f6242129c56809762ceb0ee28410d0d8af12ce7167199fa30d8966d904616578b1dc805e2b968e9ff88272cdb63a145121a22cdf0024e71ea15e5812d17a59b62cdb6,0x6bf444226ff4e22cef008ee2cef2acc5144242111f17a2d733a5ade045ad60086d4e5011dc0283844b59c9dcb58c82d5f16ad8b55c5aa645a9e7516a58b51c08ee0b50c037ea72d2d3f217f0b4fc3a6969d806fc5a6e047700cb8b4cc801bb1e96918b4bc5a562d273a5a462c072bcc01bf0865411dc541b2d1f0c0d5d962b2c,0x9c5b5e2d405b5601a363f396d383d5399ff80346024ec1188420d9412da304620b67c5b360f48f94a704b3cc7aa73403462d9705b2642079cb63de8900d1a9cb4b62c7fe2090804089b0900e7e117f0226c5b0e0b02cab334f4025f20226c2c05441b0db40a8416c18511f1401798b60c842fa72d7f05af648b09c28e6682d77,0xb03c9b34f987a90ba82a39083447140b05b4e2d9b7a5b1e0151c012f8b76c5aee409a80e0c27f348d0b61c8b5ec50b49ce967d8b4f403ab26cd3e659c6291fcb12676b417cb75c5ba62dcf096e59466021991a16e38b70c97fa828470c70be5ade0b48c59ee494664fe62dbf7a8a0821f140346420b6ec5b6e2db31a049d80b5,0x995a5afe2f96b982d2f16958b40c59fe13d4073e479a4cd14978ce369cccbe696b984065c5c4e2d0b1711ad41e170f8b86c170b92e618e228e96897312ce7141fe58935b59709801a308a02a380b83c20d2999705bd140a179703920b80c8b7fc2096fd8b7dc5be603f985bde34b7ac5bce1042de302198b77c5bc62ddf16e58,0x65b9e2c171bcd16605cd62e6722db30a9ee665cc62d1d12205cbe48cf412dab08b4b4ec53ff0068c0972d80b95c5ca63d04b4dc53ff045c9e40825c962e4717219025c2e2de316ef8b04c8f349988842aa08665faa08a0783d2dfc45e02198f51a5c7e0e6625c762e3717198b8bc8151c5bc62ddf05c560f472f85b3ef75e021,0xf05d962ec722ec3175f90972f84b96c25d762eb71759bd2eaf17238b86c5bce2dd308426a8baac5d4e2ea3174f97caafb595ab2bd4504c086b8b6dc5b46016316c9802f305d362e97174982d8305a1eb401cf1bcd16650de228068c5d1e45d162e8705d062e7f2122e7b002c62e77173b911f17896858b9cc1fccf4b9bc5c86d,0xbb7c5db60bb5c5da62ec]) (by decide+kernel)
def stopd9_6:=stops 64 [0x78b0d10f9e46be1e46874508c4f2382098d1a1034093448988843a46962085a12108d057a3045080102052225e5fdfecb2fefde79026d08cd05a44238202e51891d228400bfbfdbf788788eb630947f78596f7eeefefeef03ad7f7eedfefef20ff78797b686ad109de2024d122624607f9450f7]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 2650 2926 [0x2ec70adff587a5a1bcdd3ff29e977980ae65a09445d862ebf069777801a320be5c06285dd63d094c0e667732d02ee7069ff973d82e4f16ff83d2d3d98928c8f9ea105cee447c5e26b2fe8cc43af10969fcc48a23e2fa700bcc25cee10ccd511cf5fa9792a5dc6142111f1785c962e1f16f58b75c5334e5a01e5802f31e80e7e1,0x85a815daf8af3b5b5179190686cbc7c36761b370cd78610c9171b0b8b8505c2356f4232d01cfc5e36c70425e062efb7a719686978b8bc6c5e2ec718c425dfe2ef77a16e394978968efe892bca097898c7679787847656a20827a2bcb4a22f0b1e869b04178391cbc0c5dfef67a51820fb39e086977d8bbdc1b08cf40068c5d96,0x108c45e0e0dc7b5005762f1b7a241196978d8bc5c8a4bd9c470dc7b5005762f177a2450bd8c17af9179791daa1017ad8b71cca554715284a815daf7af395b4bd5c5ea62f4f17a58506c235ef4105e8e417a18bcfc0576146979597f02f3b20bcdc5e6602bb05e5e2f2b23b54ac72d2f270696e191ff85b8e2dc30ca553ec7352,0x5f3e2f9b142dcb32150be5c5f2612f7b17b58bd6c5e4ec704af5af355b4103388bc3c47fe88114155091f1ed2f471437d0d88be3c032f8b42f8b1a5f0e2f8363b3a397bf8363b86fb8e525ece1e8ef68201012f7b02283a839faf6a88507c225eee54e5a5ede3d64ea205ee6288bdbc02097b583d64ea08bd9c2a72d17f3d3ff,0x8098c03c50c02c098058502600e30030c6d522f9b22dd316e798faab7601fb8bffc5ff60bdbc688ed523a201fb8bfdc5fe6045fde2feb2bd2a863059cbc4c1b69447a228bf9ce97f18bf7c5fb6b4099714620bf5c5fa62fcf17e58b4bf1c5f86c72fbf17dd8bedc5f661b3f0cd98612c2e3ef517d78beac4f3636ae97d38be8c,0x60981f908e8da585ccc0a15811bb08c0ec57e340d59c10ad1f88744606e19b7181985c8c0ab508e9a5fa3abd8217b9842f3b24a17a38c0bc7a82310179b8bccc1a060563d45120176c8c02c097cf84b75c1f63aaaebe02ed834bcbc5e561d1402ed8a325ece2386a0176c260161104f374c09caebe6046301f5a24180d8c05c1,0x37060de02f7088fc4cbc60d630676dd5dbea02159d408410d88e790898318c17c60b60d55f8301b96af2f525e5f6e740f580c060c0fcec7e84104c15c0a0304f021599f166c5d51c399a8da7846fc2bc420191c060a60d00e4c6c10ac1188304318279141460960304708f2c5cf042b0b860860becc22bcb8daaa80a80856113,0xad030a7211fcc13d55d47d0acb30a30026ec7309f184d8b4c25c47ee95f828b90984587f55f880a2e3093018478365aafc145ccf0c22c17dfa5e2bcb0145c183d81d17370a17abf04051714042b168e98438c20c7a284e8fc02f7022884bd82260fe11dd173c0bdc2e9d0beec207ac0402f70983d88fc368a4b6730771839801,0xbcc3ec61ee30f37b2d1d30ef1875b1ca33df461ce23ff51430a708a30e33a61be10463073e0175ad28814261b630d712cd66aba61a630cf200bac185385685bc62ddf61cd89ab1557bea2802eb3464bd9d005d63d30cb18638c30c47f68185f830bb1853b1cc22ce982186d4c337e18570b9d801377a8c2dc616630af230ab0,0x622a1cbb67ea81ab8c54c47e629e314b06982b9df3ea36ae185b0a19a588718a1855844c51c09e54343314308c4fc62761d40cc6679855901eb3d5f2a20331863044c4dc47f68246266312f1895918938c48c623e51ea623617988b8c44c621e293fd51467bfcfc74026e421d2d5e6b69fa57e271648c42c620e31032a3530ff,0xc50d319b23113061ee040f2742f9f22deb0c3d432d19f6a081e3508e36b6185f0a1ba588738c65c5a0207804f3068037611686326f4c63c6316318711fba2804dc8c60c62fe0c5ec8b4c5dc01ab834f401bb00a363173006ae74c5bc1a316b6b0357098b38498b183518a18c43c261e6035718af8c56c62ae3d13a17cd916f38,0xb8c6fc21168ea311701458c3ec077630df18698c33c61be30cf185d8bf8c5f962fa316f7861aa25a85f2a1fa014594f9503bb2106880c6ec47e2e46143b4b10eb7b0117c615eb410b42121a198cd9022f99e615eb501eb40944af3aa18c97b3808be31b718d9874f4b76c635e23fb412d05e02079d31ab07698d3b5898d18c67,0x544301af0b008dc6854498e78c72c8c46c035e30ff01c18c57c62b659aa5f9e740c01af0cf75038318f388fcc78c63be308f3a608e143f4b10ef223e2f316318ed81a711680a36123e2f30d3185980eec5f4e616a7a025d8a71140a1798eb80eec01458c74c185d8c2cc50598df901a639e0c72c3a638e0c0a2c638600eec011,0x16c609614474b10f719098016b0990783023701dd8c6fc21023a0ab516ed97a8c82c851feb19b7062010d817808f6743021b0b1320719018a1a8c47c04363103023d89665fa6740c021b0cf55047b1a84714434b10f318ff8021b008f61003764b980776318f18c58c7ec47ee8a0137231f718f9831ef2006bc63d600e0c1abf,0x4ebe7546d7c0b9f8558c289611d7087d8c8ec646e016b1919802372131477a813cc4154401bb1a1542f756d404be322f7a9191584699138da5191184190f8c86c046e1190b9185f8c2dc180b585a320719018d0aa498df875189184c41c261c630db186b8c38c61ae30bf17f38bf5c5f562df70c2543049e6a046e3093183f8c,0xe32732069b064de47a1935804dc2cc8fc078d434c69c62d61004dc64d6d7834d8c99c64c6325f2120c96ce992bb59a638611474b4c7f6235b0552d30c94c649ef401374ef501a6c908420324b15f8b3d825a0c91c8c90c84191f918d18c67c62ce4628e31272310b186d8c2dc8bebc5bf62df330754f75635aa9e2aaaaade55e,0x78415fc64863217067d5d1798e98c5cc653632971895963fb10026e0b80cbc57d8d2a202bf8044ca4c47f68c6242026e4818acb9ca21f4013709935b5e0c5642121a6356316f0881f620b7fc1880c5658ce7fbfe809b8c9adaf062b0651e328b0a31ea8519439d8f866466320f08a3a5a0bcd43283193fbd327b15f8cc19064e,0x7c65501370063e108afc36319ef4657601108063e43a8f401371939840c7c643e321b063d642f31d719078cadc656632af19558c70c3a8c4bc026ec7436a4511703977afb19d404dc018fbd8832a715fd03518cf7d232a3201b4c0368b1324702f2d745639415ac3101b4cb199f978808026e3d48cb4afdd1194f8744211e993,0x6b8012f6391f86996991b01ffd10137194f81047442e7043d5d6a8118cf78026e32bb006ce5e863d4cb3c1aad457e1b46576100d9c2009b85864467417898e53d406201b3b9dd29cf962026e00d9c7a659632c71699618afdd2a32bb0063e0ca8c2ef9e8026e327723991980cafc1a02f317709899804dd8e36a46bc41eaed51,0xe5d5198990686ccc3c36e648bad8514c23bef4440968874330b2019c703f9983a599818cbfd8e61360d32fb197d8cb8c65a6f44a0997b92117309708eba552e4aa36de3d15e2100a4e119798f434da114143a36d61175718e2874b4cbbc338e32eb4b174f09973836204c25c0997185e88fe810678825a65be32db08745d4c19,0x4cd7c1b004bdea3d1799ad8cd5c52d011dc0266a6309f7b3d3ff29c50208874b4334f63cb10919a581fc3174f6b334719a1b1cc27c65f60138c65f6106fa199f9199d84ccdcbd48cccc665e04e35a8082c5dd406ec1a663610665604e319938cc8c663e1331b63998b8c26c1a5c1e47fe170784c635f676a8271aa8ade35e46b,0x8745cf4701b8d8e009b83]) (by decide+kernel)
def stopd9_7:=stops 64 [0x20496d1a0b708145891fd227ec114200408188985211098d1dec222c0a3bc8441fd4c2708859a8eee11095d0c11420040813fef444fdcbc4ba8d1b7de472f0b7a344bf791cbc4828c48e914200488978b22c185810d0ad9646a71646839d08bcb2024d122624748c11420040815fdfedfbcb1e5fddfb7ffe435f3cbf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 2102 3263 [0x36339719c98ce3c19c5898aa795b0ea03718ce1c6706fe2a43f61f7b0f4b86dec33a6187f0bb38515c23c6f4cdfc66f6004dc5a66ee3373199b85082f336f1c157c7ae3a3443627a0919b5919b38cd8c97f35747a4c36ee19cf0c3d85d8d9f8ee4c54cd1d964e93f5020223a5a3396012f0baf806e3638026e334364360097bd,0x825ece671e3367201d7c092d5072aa66360cd769e667aeb4484810294c0919b18405024bd4cd3c66167411326a67a6b46dfc33ae18830bb5b1ccf3c6796097a8678e33c35a67d4cefde8677633b7012f549dd6c2a8a21ff0fbf84103392f0cecc675e119d581fc338b0b1c13353198b8670436eb6fa19d38337b067460ce7c67,0x8519938cc8c5a239413d0082c1ae8af44d03c68160d01c1a01803a33a67fe0d19fdb581d1ad33e306e67ee33f314f4cedce893aa960d432d1f1aa074633ef03f99f58cf9c87a6c370618870a2da5bb339319b785fc03a3008ee3d006ec50cd6c2198f925a6986ba50cf8c03af843a04b5456b0c27f33df0a01d7c5044cf6c0fe,0x38e08026e0332b234343f1a1d847bfea007770944291a118010b12b5407ad028880c86325ece03bb874f4d0dc686607f339b19b5900eee2d256a22890cd7411e399a17ad1d1342b062684e0190c8d08c006d8ceece8939a9605432d3c5a832186e1c3116145f4baf9a0f8403218b4f4d06c682e341303f8672e17802de0190c,0x65a51020896aa31066fe2dc77417999f8cf82804dc2b47d40689646806345f1a2d914e06b8e268ae07fb425e266f604104a009b81333b7a24688e4685633ff2042b9a2384451d2d04d14def80978661c199bb858e009b834488f7c333720d13d1ff51a258d11c8342719fdb58688e111474b4a789543186886004bc2cfe13373,0xd86e4c371e189b245dcc2ace146308f98440c31804a633cb5a26f5347715c54f73caa6954d6b5e555e79540b464bd9c0253069a398d1cc47d4d19c68c6b442101a3784086756242a2d7d6bdaa3881189708f7857825bec346b0680c4e36678e4daad856beae7f558ce7a04d19c48542d0433c30d8d6bfa87b4633869a3188fc3,0x8ea95cd4d2ac2a72d17f3d0141c538fb04cf3c84c6a575510f00f3d6822164aaadeaafd0f40b464bd9c03cf1a3988ea804a634735a8a084620d29c834a31a4f8094c28d348f081a4d90692e349320d23c9348b0690e025319d788fada032e34837a00dd81ceea995533ad7754e775e02a78750253110387e4d6a347f20d0d9a3,0x6a5f54c2b59d55e75540869a634cf0234cb1a639110590c64bd9c038b171534c3022474d1bc1b6cc609a5b840bcd22c5004dc7a368467a697e34bb0209a438a009b914604cf8d29c1a696e58e0835a55009b87d0267c24736d0d940a0f7b11d0ac72d05f5ad450141e18c67f7fa05078134b30026e0d86da0695e04085e19d98,0x4a30437cf1dc12d0425b557e8695e34349b2401371e9a8180d29c69fe1b7d96fb0501fae1e9a7d80d25c69260d034f7168026e431869be0139c6776b44baa5655561e8128c97b3809ce11a478744703c04e75a69be0442c9555bd55fae82260d4d3cd6869de34eb069ce34e31434df01a6f840e2c9bd4d36c57155e9a6b8cedd,0x4d48c22d0d4ec6a2ef5141354b0234bf10b50f4420346153969aa38a7fe26a86286a7e353b07a09a9b8233ff4847fe03f5920d4cc8d4bc369ff81a95835272471cd2ec4357d347ff4213e80fd6f60a109f86c09ce735231a8f846a363517069eabca239a8991a838de38b90f511eadafbec7715e5a6a1e0d350b0ee6c406a0e0,0x9dcd5cc50d5bc6ad6f620f7c09c0d44c0883f8a22d1026ace77c47a6ac607d9ce6abe0d55c8a089a83b1c77f4023ac6aae58e52d4aeb55545011d618c6797fa047581355b14013706c36d0355763969a9f8d46c0826aa608c01372120447a009b807871aa7906a5e134474c7b4404dc843a9656abafa03c38508afc36319efa0,0xf53545e1a24117f035b71e81ad98b5021016f14af90752a7a968e869a9588f8bf81ad78f40d6ac0a5fcd69c6b4611acf8d66c5108a20113dcfec1789aaf97f3735971ac9aa3a9ac781212a25551dd515aa6a2f5fcd57c022791ac58d61c6b06357f211a9784d48c6af6f4d5dc228eebed0d52c8d50c50d49c9351f0686f0113c,0xf0c62b44235eb73c0d79c7a08465a1af18d35df1aedb1ca4bd9c361befb31c42e99894b406e31aeb801371ae98508e8e39a21b0f7cf50467a204d2dc25004dc6b9e045a6b96298e29233d294abbe00d18135c716a28947ff8e04e8d41b3d08cf556a894ffd0239ae199c57e3969adf834d6ede9b68cf4409cd9df1dc104b501f,0x276f9994ed4b47651a8691f3633145fc0d8bc6c5629e8291b138d88c09b0f8d86c2fe1b0b91b098451008a6e7f60bc5fd1aaf8dcd83c6c16a66a6c0e2dfb9894d4774f569fa8bff8550114c9dcd80c50d7fc6bf6f620f7c09d1d7f355f008a61135f70c33543e8bb35f31af78451dd7da0a9b2a844a572a3af2d35c3141138,0xf7d67546b6b67d44783504bb11098b40d97c1b365b0a3584442c9188f4d94c6cae1096a365314e2504142af33db73cc7a30d888206c7e0d85c6c261079fb6606c9e364b1b2380693aa450d90c3b8629ef0228c06730d75c08ce681b8c66f6f4d73cadd4a3b9b1f900da80055d4e545e1a24117f0363b1b1b8a7a369440802de4,0x2c6246ca610aa72d1012ec6ca6108c35e71b3b836731b37812ecbd33df009bacea9b35953826cae36671b318f5ada9ffd9f546bd60d59c8c]) (by decide+kernel)
def stopd9_8:=stops 64 [0x34436866ec101268917f7f7c4bfba47f77ef60a11a1715086ca1a12b508d6a508b161a1553fc0044a3bf77f7bf00397f6832befde126bfbf7a45fdfdf12fefeee97f7f7607fbf780508d044087424011c00317f69ff4520f0a089805fdc00fd700104625fdfddfbc0040a1b68c2b1fd81de102a17725b7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 3098 2181 [0x24dafc539b5d8436b71b59836af1b559230da9c6d4601a746d3e369b15ed8a32ce9b4b8da4c67c631435a8b15c518e367b1b318a7368f1b4584a0a2821b4390812c5314618128c351c08330ee1a6bceb7d10686d6306d3d368314e6cfe1dc4630404dcf94e3bda11891b2b8a72d1dc502367b0205904dc72d004dc09ff86c37d,0x46564446613a1a75376a994ab3f5252aa4a96a6535364a9fd5411271b85837920180177234174407ec8e6f24faa4dc1c1a6e0636aa86dfeb6221e1d0db3c08016f0ef9e9b35bd88016f047c36fb06dee041a06de636ef08a36eb3a6dce36675a02638db8c50db7c8a1bc0a836db236d7236d31b67846d0e36cb1b639168a36c3,0xb1baf9d34ea6ed594ab3f5375b26a5a9bab8dd4c6e9e374b021108d017721133e718a599cb16c51a610232f135564eacf565bae515fe6a2bc420116c1a01198f4dd1c6c51b374309b9f8dcec20dcdc6e6628ce7882333e00bb91b978dcac6e4e372306e3e371b0eb3974f8291724942c00c78901c00bb84dc5c6e261362370f0,0x35c4c46005dc465ebe2ac9d59eaa81554aa6fa637cf1b46f960df1c6f8641bdf8deec6f6e37b31bd78deac8de9c086f46379f09bc18de6c26f2e0437931bc784de1c6f16378709bc191b6f8daec6d1635fb09ab584ddfc6ef637771bb98ddbc6ed634c73a5fd62ea317338a46c9261f1bb38063c6ec6017700c38dc5c6e26232,0xb889e8e055638231c0f9d45d4e10100aac270360d0d89447137a40d6738171c0985fc380f0155810d36669380b1c03801773a85fce00c1bff91bfd8437f7086c10657a882092d5f60a3789bf98dfbc6fd637e73a2402e70030e0dc3ce886fc60df7c1bed837d71bc58de6c1b478d7fc1ab7834cb19f58c53c5fde2e6b162f8a,0xb8e1cc70de386b1a679d2ff317558292324378030e402ee37171b898d2a9b9538673a50de70c6385f0870b63857070a6384f0902081a26f01871c258e11c7086383f0707638370ecbca47c20870360dc5c6e26088dce9a55372becd8ea2256378030e2802ee007ec3d9574a1bce0cc705e10506c382b0802ab20e09c094673c1,0x383b1c1b8e07c6fce376f1bb58dc7c6e362333111d9d346a6dd592ab3b5946a9a92bb157f8a9438c71c618d38bf08879d8240710e3da34d319f78c54c5fee2c63146d90030e771138bb27738b720e2cc715e38ab1c538e28c713e47136744e25c712641c47811c45810e20c710e388324db8c26c06379ab98061c70fe387b1c3,0xa1b0df451c9397a724641c8f8e46c722e39131c878e42c8e41c08720638ff09c718e3ec271ee0438f31c7780a5c71ce38eb1c739271c6136e71b5f8da4c6e8e34c719ef40e37c71b634d73a17578b9bc5256292724e35c504d5dc014b84065c71a638cf069ae76d102f305d5e2e6f14a38e32c93444a1e1240b014b8e1bc70d6,0xa5c72c6395f072b635d42fe72ae39530729e41ca5804fc728e39430727e47a72761147d91c9b8131670251b0393cd63c03ee0065c54ee2a731c6f8e36c25d664db80fb8e4cc1a725e392b1c398e0fc6ee637231a357592aa762adb112f071d638fb014b8da5c62ae28df1680a360d00aed8e466ec933536aace560facb55a8e,0xa6a3ae515d82bfc5444cc735e39ab5fe6bde39a700cb80a5c71a638cf060067434db09317ad39a3240bcc175d8b9cce9ccf8e66c732e139936d75398f0a5e89cc58e61c1cc18397f091cbd802070086e72ee397314f44badc36e040e38771c218dddc6e4e342a2c8d53b0d6dbb396f1cb585fc3967010381006ec574e0cc7c90,0xfb8e7cc839ef1cf58e79c73c639df1ced91ceb810e74c739e139b31ce584e71c08738639bf09cdb8e6ec736e139b3236eb1b618da6c6c161359309cbb8e5cc54ee2a731c698e33c69b613003175d8b9cc5266292f093178944c2481e1387f1c3d8e12c708e38231bf58ddfc6ef6372f1b9588cec447e74cfa9b55642ace5651a,0x45e0e8ac1d1383a231cdd8e72c1b4f8d83c1acb82e2719fb8cfcc62be315b18038b42c58d62c6714738a38c4c6625170482608cfd9266a6cd59bac1f596ab515727aebf5fdea226e3a1f1d0daff35f31d0b8065c8c01c8e84c08ee2d3305c4e44c66b4e83c04a6348322d0b00dd8a9dc54e60e82c740e34e80c6ce7fc8e7ec1c,0x3a6f02028d1083a3f09011f8e6ec71d65685cee2637088047e4710e04de2c33acdb2f1f61acf68047e03a6b1d338e98c1a91074be474b60e95c74a63a3f223e2f4736674e38c51de037830749ea717f1a71402de10e92c8a70e91c8e47c441d2183a3f082d17a39cb1c7d8d37c6016451d6106f36751d1d854e5a746e3a33087,0xc212b4d108e70c72f639371c798cfec62d62d931d578eaac754e17f241700aae0e22c50de4c4486346a80de0283aa31d4f83a9b1d4b83a931d4780ea2c8a2116945fe9ce88c737e0a7dcbd38ef1aed2c6f14798ea1c750629cdf5c6f1e10e9fc1d3d8a1d1f8451cdb9d38e70827106046f0e59402ce011f8e9dd6943788e9cc8,0xc724e3dc67fe316f021c478a1bcb822471a150f7c4751600a1c2fe075de3aeb169d738a54c75c63adf06f4221d6d9021d6b81041470ea2c209d298e90c1b67ad4bf81438e89c7a80ed2e7b0931d802870bb88df6cbd88fefa4e781a8e802870bf875a6b43acf3a75963ac71d6183521d5f83abb23ab709d598146afe75160155,0xc764e3b2317618b1cc52b6290304a3e5fc02731c4b8a1bd191d8f918a9437813876363b17076263b0f076161020802de3b071d5991d478027300868936135a013984e8ac739e0a9fc3e9c7f8d00c62e63b031d7f9175f829572b0946d6804e61dce24c08df7c6f3e04709cebec1b69c61d7b83af321051d29805bc74865fd239,0x8839d73a720e2ecb163b8a58c520e009ac1c4d8a1bd3901bc09c47616009ac97f1212041a52d3b435ecd1d9f907676043b0b08108a5a013584e8bc7a0eda5d8e0a57c1804d64ee237e33a90842097813a38217f106a465a1bdd48ecdc23b33027616051d97805bc76563ab72fe7526009cc212b4d0d85c8473a6397f1c9d8e40,0xe00bec74f6474ae0dbdc6da636ab1b0d91acd8e77c73b639831c9f8e43c72163b731db78edac76ce34e32300f17678b9fc52ce44c7e252300a98906c7146389f1c298e13c704e37f71bd78deac6e6e37331db18ed7c76b63b571da98ed3c4686224b3a67d4dbab255676b28553525729aec35fdea227648ed2c23b470bf825a0,0x2380bec6d5e361f1acf8ef3c77963bc71de18d39c680e317b18098ba0c58f6290b13218949c02a6241f1ddf8eeec776e3bb31dd78eeac468ec933536aace5611acb15a8eb945760afed5113f1dd391dd18ee7c77363b971dc98ee3c77163b8723b831dbf91da3813b331d878e95c748e3b7b0a3af30275763a971d3d8e9bc76e,0xdc0220ee5c771e0414769605fd1d9b8ec5c805cc834751d7b849d5f84ea7c00b9842296a36232fe8d68c00b9839eb1cf18e61c72860e46c722635ef077e63bef279abb90eda5da60a5ac9094acbf9211801730715e38a71437bb1bd99077d60de48062883df0273be71df18ef7c77b63b3b076263bd7075ae0ea6c77a63a6f1d,0x5b1d258f07c089d9b8ec5c274fe3a731e0d85fceafc753e3a7f23a5b06df636d71b5991cf78e79c731639471c8f8e45c782e3c131e078f02c69d64602e2ed717438a5bc8991c02e638b31c558e16c70ae382b1bfd8defc6f6e373f1b9d8f01c78063bff1dfd88d2c449e74cfa9b5564aace5650aa6a3ae515d82bfb54450c8ef,0xc6d6e3c4b1e238f10c787e34ef1a078c60c60362e8b16418a44c4c9601731e1d8f0dc78663c2f11a7b24cd4d9ab375846b2c56a2ae4f5d7ebfad4451c91dfb841d9f84ec6c84d0eb6c27546044212036272fe26b4e005cc6be60f0ac784e3c237a1a058c5fd6963f8a43c2f252f2fe484e005cc2106f0d8c67bcee6c7726123a,0xe4014f91c5d846f965ec1f7d204e8e02e60f1cc0053e03acf169e378f1ac78ce3c63078be35d3ba31dcf91d2f805bc9074be136db0818b8e7dc73e60e52cbd39230eda5db62e8f14b9924c9e03173b9c5b8a837c71be18d9ba1822533a19f5b44d455d7ea6f114b018b801732fe1e2d83c571d8d83c532fe789e3aa31d398e92,0x1f11178a1d2d5601e58a62c88f8bc475594c5811e4f801ef539d198f4f26c7936110d46d5e2e6826318733a462280db6286c50842108029f21db44a00a7c319ef4701731dfb85e792e3c93014f8016f1e479db40f22c553e0f21c7906f43c7f23c7b14773c7706c57f0efdc8029f0774e11c62e7117f00a7c273f639273a25db,0x3c88f8bca712b76d100f2c531e120f34c009da9ce8dc79360141c793610f33c1e6591e63908f30c746634d8ac797e01ef1e5d8f2dc0a0eb4a09c04162acb00dd8f2cc181397a5916ffca0ac8d8bc8d6bc8a09c6836341718c78c62c604e2c8b1415801ef048560507112b8cda81e578367956d76a222a646ba3ca7539e518d15,0x8a040753079e61045fc1294e220f3bd69d278e8ec1b19805bc203a98d8ac83ceb47fd4683e31975a591e297f0201d4c21083651825114e00b784523e87514cf8a53969d278e8ec79a63c9f079ce0016f08eda2402dea717f3d3ce30879be3a37063260d2d013cc81cfc8fff1c896c665506c37d420f36c79ae4006d850ea10a6,0x2317f3a531d218f36c794e2d29c0e94c74864076964b8a61c5191f127a798e2d0f45c08400b791a138c69d69e898a728bf802de10420941404ff8f43c2228283a3f09e6b8f28c68226de63d0b5a8117808da203a3f1e838f40c90f3bd4e6d963cff08461d1f8a2342318cd916498a60c24203cfb1e7b84a9c0f37c79860da9d6,0x4140809d3190a343318d784b26c53963503275457825a1a034b8f4f4dc6c1093411017dc228ce7874c63d331e9782d07d8680bee11c622d670de7a563d2706cb4a30a71c51969e798a23d3ccf0bf802de07d87a2e28c48b44f48c7a3e29c301e738a2fe7a79964210841a158c6ac2248c3408df24256814df83d1b47c34]) (by decide+kernel)
def stopd9_9:=stops 57 [0x186201262aa985e01266ca985a01264c689220126f168636062ebfa40934fdc483128d0cca44712065a35912238904051a2972c42aa8d14c9622dd468984b10fea3419e5896451a2db2c49629fd213ac49fb8e874d1a1fb748e3a15f46bb3a458f1fc24d122df891d3043e305ba1a107608d4a60ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1645 3913 [0x654b0ab7953d5b07aae3d53012f97b1e557a7515f65408dd5f5406ec7a9e44cb66eea3b9523cafa75fb2a59462c9f14e98a73c4cb625330485e025f112f87f2d68df3867ac31f617af07a960f51c69ea18d9e9f8565c2986125b08ad8232530097c22121a8025f213ad028899c96325ece012f8aca96153d3d3b1e9d8f4bd9b4,0x3d3d5f22810263d6f022fe1a814ded57a594e29db0890cc0409906da1bf620f5ac2023ecad1128e8128cf7b3811f617f3d3d6706c36d3132c2a50a75c5a009b83404e363913187f3d68df5867bc31fe17b306c37d08c94c14244030981288486eb40a226b258c97b380c262c2a7a760097c7a763d3366df61eb183d5f0c9e265,0x67b3e14cb1be8a3d9b23ff10223d976bd6b54f4050d4ffcf64c7b1e45103cf5bd43d29c50821a1b15e31d56b8ab3e461b140816578a7ac04a7809d1c5fc094f069059ad2821ebd906b7754202cab14f38253720286c1ec59141128bfda3188b4f61c24f60c7afe3d6f1447a7ac617f28ee3681ebd8a30d3d771eb980f5ac517f,0x4c7bae456955e8e8596629ef20174c21083644f61f0f141405154f74c517f11688f6b5aa10f70c7b1e41ebb8a9afb089dc3e16371cb4f73c53ff0d86fa7b96284fd7d87b8e3dc30462158e739edf91ff9e887b760427b6e3db31ed7ab4a9ed5ad3da70a13d733265054aaa8820c195adaa2f44486effc17ec44e61f0701ed183,0xf5ac473005cc4254a2a8844715abeb69efb8f7cc597629ff7cb53dcb1edd8f66c0395bd87bde1dcb20770f79515239ad615d7a28c129c3deb023d6b27708f825120408596e29f30a04227f2286b38111628bf9e9ef38361b687bc628c34f71c7b2603d6b0462fe7a7bbe40802e64d7310bf9eed805d3090d3a1b52108d17f017,0xf118173d575423e1f1f0d80ac5c56260f85decb9441f0bbd457fe3e1301e9677c13d3e0f0ee7fe284484349aaa36af178dab56559cb2fc540634630457969f058773d3e071b39e919ef0d28c8f8ee1b0477c346325c36083ec43b800ad8111dc0f5ec2a64ed49ea94d529ea7ad63e031eff8f7ec8072b1ef188e67bb63dd36bc,0x58b4f92c1f1b8f86c1eb79df11e9f2385fc3d8313158f95078b4f90c1a3be394015b4b86c37d246a841ce7c7e03e3b1f1b83e3307a00d1a5ca20f8cc8ac5c56260a87cef888f9e8811ebf91324aa4cd414102e0f8bc7c56aa6b1fb4f89c00346424155aaaa05986f4a82c540e0ac5dff9589808177b04420d0d92e02b6f493a9,0x1dc10b32c542e47a7cce40479825c361b6824047d404016f0ee027a7cc63deb1f2f8b5002de08fa287cbe4f987c763e1f2252a7cb603d2cef827a7cae3e530ee5a900f16005bcefa7cd7f4017e1569ec3825eae802de01e2c7c9e455355e8e8598e2a134b80f1614200b5c1b18cf7d0802de10485423116a7ccf92c523e811eb,0xe8060603e9706cfa4c450e2d19f30bdd8535d5ffa54753e8f141107be63e8b1f438acec7d06120aa7cfe3e7b37156e6a81048a7a5646094fc201818a247cd62bfb7d890223def07b1611075232a3755142bc8d6b5356d2cd7158f91c630403370af1dca1a7cee3d3e731b38c3e6f1f35894ec512210716a04230f7ac04b5410d,0x50acbc90123c210837ec406f0270212a517f10681eff8a311e959d95a1f598f9ec565609322aa0911458b467dc025e17bf00dc6c728026e0d3ebb06c012f7a083df7040d4fadc7d66436f5420950c28f9bc0097ad19b2a2c708c013701f57bdf6242f440c0c7d563ea71f518acfc7d3e34fa6c69917511c71201375bc854ac9d,0xd48cb66ba884009b907acd020966f8ad4c8e0ee0afb434fb3c7a7d9636b183681085877f6205011154204b36c569e1146088441808e751d477b4a2102a33ad495b4acdc21016f0a9ca2fe7a7d8e1f61f018a3122d13eb71f3f8accc047308c5fcf4fb0c8017337cc0443413dfb02155a2fe02478fafc82b3f0fa4695a96b6f1f,0xc621dc1539689e9f778a7178cb7de67dd603d2c00b78f4fb9c7dc61dc10110bfa0211c27dbeb57a24084720db43671847308cb79311e9f6d85fc232d0d3ed7639497e7c361be8465475296d455108f7d810863ed306ac70e3aa56aef401375a04218073e6da1b33eb]) (by decide+kernel)
def stop_d_9:=(((stopd9_0++stopd9_1)++(stopd9_2++(stopd9_3++stopd9_4)))++((stopd9_5++stopd9_6)++(stopd9_7++(stopd9_8++stopd9_9))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 (LA stopl9_3 stopl9_4))) (LA (LA stopl9_5 stopl9_6) (LA stopl9_7 (LA stopl9_8 stopl9_9))))
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 32 [0x24c241883a0c0280000408882f02c0f0101e0281300434009d1585c0d80418341900950b8541302a080467f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 1526 1015 [0xaca107595941c387104c94c86a664a64dac979543870e3b875d987ab9991d722022841d021c3dc9a2319e4f76a66f8a8070e5b357713264c99321c39903870e1c491991be79164c06a1c3870e1c3a77ae2aa733609083a00e1d0870e1cd2e9a94dd793773264c9903871070fe8712c67a664c8b253750e1c3870e1d3bd995c9b,0x990e841c0e1c39a6895e4ddca64c990e1cca0f6870e20f4cc99cca54cfd99164df6a3b870eb730e1e9e61fe661ca3a9b95726c121070e541c38710c93ccbb2a01c3996543bb89932b2841d6565070e1c4411991a67ecc839355a993265653be4ad9995fb3378a5566620801a764ca0e810e1c4d1ea20e1c381cd365afa6ee64c,0xa6ae57655c820ee7b5d5d678b338eabd323ba3551322420e541c3874080d4e5aa1c3877712990c870e01c3870e07754dfaa8b38f9f5cc9da99153c6aee020a040728443da1c40c664a54e66a53c0a870eee264c9932643870e640e1c38704c8db338cc87400d39073a3a8ee1e9661fce61ca2a87326a73555399bf609cdd508c,0x65fcd65cfe664bd4a4a97f534ea7654f9aa4b5506b928ef93f3a870e1d024990e68b3e9eaef30383be551afa64c81c0e643870e1d65070e1e13f52b29e565070e09f83514c387c4f53e4d167ffb5cc124cef3a59edcfd67941eb977c87242a5254bda995537ea7b5512aa3d5326565083a043969ac4c38728efee4dcea1c3873,0xd52993283a0454ce4f21cde7673f7251df202c9804b765070ecf30e1f4e602d7b2b9661095059314352f6b69cb53e6a88551faa95559ea503bbe57dafa64caca1070eb2b2838729995ccb66fb37f9d9cc475cd12552eaa9dd4592a1c068d93fca870e1cef6b4330124cd736d9e4a3ba87513264c9903870c870ea73559c3ce66,0x27321ea56542faa8c6a9b753dea82551faa67552aaacd584ab435c8728034e0e02d7804831dccf661f0661c98a80b2665981c1df2d6d7d0381ccaca21982d788e793207779e70e61c3870eb281304b70a61c3ca749da69b3779e4cfae644d404dc4dd4120d95aeb977c8727aa59d4cfa9b953dea85d522aa635522aae5579ab0,0xe7d8838704d08867133d9995550069d91074d987a398720aa1cbaaa019bc7ad51faa9b55ceacf5403bbba15f4a64c990e6423992cc9e6d336b9c6cee67cb326aa5654bfa868d51dd542aa995546aabb55b2ac25597ab69570ab928ef9012dc02c9a2661c84a87c59a04832ecd7e61c1df2cf56d3264c9903870c87459a3cdde7,0xa35546ea9c5545aa8d5586ab15574ab195636acd55b4ab895782af8d4165022a63266870e51df202c38041b650223b2a530be69ce76b309aa9815246a1c39bb5107a54161c8854b4323bb4156e2a2f2d4c9441c3ae4c13b9d1cfce65bd444efa8285d535aac75626ada54401a77260345b2fb30e7730e4f5439eb3c99f5ddb7a,0xab39ebcc8ca93952d2a6654f0a9e3510955528b55c2ac655b7abdf521ca87016f640447202fb18ccce60b0e619872f6a1d0bae4a3bb9d5141c069d903870e0741d326088e74c3a0e813041b0a61c390cc8e64b33f98b73039735c9935c876f9c9cf567eb324aa49d4aaa99f5342a72d4f8aafe84540bed90ec3d72ef90e1d0aa,0xa4f54b5a9c95422a6cd4387496a2034e4faa819ccac5584a864777a2b015462fa81c3264e4fd3219aacd5e70f397996733de64e54c4a9b95402a8c552ba89d552a95556aba5580ab3956c2ae3d5d6abe157feb0e562cae4a3be4041b00b0e839805f6519a9cc39e550e73540e0ef96deb6993283ac8b21cde6733679a779a939,0x1f366b766849ca96f524ea1c39a75138aa7cd511aa6d552aa034e014bcb8d4038d656d732af9561aabbc8f5284330399a9cd5671338b9dbcd0435497a9655326a70d4f8aa3954d6a25c2ace55cdabe7586eaa48a90cc069c0ade0ed73c87359e43a115c873e6b90eeee6572640134b53379b6cdbe6b29073d987979a43cb320e,0x2930497e6f33ab9d6cd0a2aaa62d51e9542ea91d548a82c1d44f05606ac5d5196ea034ea4d02b38ccbcc3c3cc397950e59543daeec9d72026190339a4973659ccce6e6a730e]) stop_cfg stop_l_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
def stop_d_11:=stops 1 [0x1ff]
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nx:=stop_x_10) (stoph 29 1015 [0x3264c99321c399321c3870fcd57335d43870e1c387]) stop_cfg stop_l_10 rfl (by decide+kernel)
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
