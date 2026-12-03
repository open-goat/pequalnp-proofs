import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127856__k14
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
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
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
     match aa8 c.2.2.2.2.2.1 i with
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
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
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
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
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
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0x8888888888888888,0xc0c0c0c0c0c0c0c0,0x3030303030303030,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa0000,0xff000000ff0000,0xcc00cc00cc00cc00,0x3300330033003300,0x2222222222222222,0xffffff00ffffff00,0x8080808080808080,0x7070707070707070,0xffffffffaaaa0000,0xcccc0000cccc0000,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0f0f00000],[0xf0f00000f0f00000,0x3333000033330000,0x3333cccc3333cccc,0xcccccccc,0xffff0000,0xcccc0000cccc,0x5555000055550000,0xffffccccffffcccc,0xff000000ff000000,0x4444444444444444,0xcc00cc00cc00cc,0x33ff330033ff3300,0xaaaaaaaa,0xffffffffaaaaaaaa,0xb0b0b0b0b0b0b0b0,0x7700770077007700],[0x5050505050505050,0xf0f0f0f000000000,0x8a8a8a8a8a8a8a8a,0xff000000ff00,0xffccffccffccffcc,0x2a2a2a2a2a2a2a2a,0xaaaaaaaaaaaa0000,0xffffffffffff0000,0xff33ff00ff33ff00,0xf000f000f000f000,0xd0d0d0d0d0d0d0d0,0x7777000077770000,0xf0f0f0f030303030,0x3f003f003f003f00,0x5555555500000000,0xcccccc00cccccc00],[0x7f007f007f007f00,0xaa00aa00aa00aa00,0xf0f00000f0f0,0x8c8c8c8c8c8c8c8c,0x5555ffff00000000,0xff00ffccff00ffcc,0xcc00ff00cc00ff00,0xcc00cccccc00cccc,0xffffffffcccccccc,0x88888888cccccccc,0x6666666666666666,0xcccccccc88888888,0xaaaa8888aaaa8888,0x5f5f00005f5f0000,0xff00ff00,0xeeeeeeeeeeeeeeee],[0x4c4c4c4c4c4c4c4c,0xff003300ff003300,0x4444cccc4444cccc,0x3f3f00003f3f0000,0xaaaa0000aaaa,0x30f030f030f030f0,0xf000f000f000f0,0xf0f0000ffff0000,0xff88ff88ff88ff88,0xc0ccccc0c0ccccc,0xc0c0c0ccccccccc,0x33cc33cc33cc33cc,0xf0f0f0f0,0x8888cccc8888cccc,0xcccccccccc00cc00,0xf0f0f0f0c0c0c0c0],[0xa0a0a0a0a0a00000,0xaaaaaaaa00000000,0xa0a00000a0a00000,0xffff8888ffff8888,0x8888000088880000,0xcc003300cc003300,0xcc0ccc0ccc0ccc0c,0xcc44cc44cc44cc44,0x22aa22aa22aa22aa,0xcccccccc00000000,0x88aa88aa88aa88aa,0x7777770077777700,0xf0f03030f0f03030,0xaa00aa00aa00aa,0x33ff000033ff0000,0xaaff0000aaff0000],[0x2020202020202020,0xcf00cf00cf00cf00,0x3030f0f03030f0f0,0xff80ff80ff80ff80,0xcccccccccccc0000,0xc0c00000c0c00000,0xc0f0c0f0c0f0c0f0,0xffffffffff00ff00,0x5050f0f05050f0f0,0x3333330033333300,0x5500550055005500,0xffc0ffc0ffc0ffc0,0x7777777777770000,0xc0c0c0c0c0c00000,0xc0c0c0c0c0c0c0c,0xf0f0f0f0a0a00000],[0xfcfcfcfcfcfcfcfc,0xccffccccccffcccc,0xffffc0c0ffffc0c0,0x88ff888888ff8888,0xc0c0c0c080808080,0xffff0000aaaa0000,0x88cc88cc88cc88cc,0xeeeecccceeeecccc,0xfcfcccccfcfccccc,0xccff0000ccff0000,0xafaf0000afaf0000,0x3030303030300000,0x3333333300000000,0xa0a0f0f0a0a0f0f0,0xffaaff00ffaaff00,0xaaaa2222aaaa2222],[0xf0f0c0c0f0f0c0c0,0x2222aaaa2222aaaa,0xffa0ffa0ffa0ffa0,0xccfcccfcccfcccfc,0x8800880088008800,0x4c4ccccc4c4ccccc,0xc0c0c0c0,0xdddd0000dddd0000,0xcfcf0000cfcf0000,0x7744774477447744,0x7777777777007700,0xeeee0000eeee0000,0x7777777722222222,0xffffa0a0ffffa0a0,0x8888aaaa8888aaaa,0xcc88cc88cc88cc88],[0xcccc8888cccc8888,0x4c4c4c4c4c4ccccc,0xbbbb0000bbbb0000,0x88888888aaaaaaaa,0xc0c0f0f0c0c0f0f0,0xa8a88888a8a88888,0xf3f3f0f033330000,0x33333333cccccccc,0xf030f030f030f030,0xdd00dd00dd00dd00,0xcccccccc0000cccc,0xffff000000000000,0x5f005f005f005f00,0x55ff000055ff0000,0xffffffffa0a00000,0xfff0ff00fff0ff00],[0xf0f0f000f0f0f000,0x8080cccc8080cccc,0xfff00000fff0000,0xaaaa0a0aaaaa0a0a,0xaaaa00aaaaaa00aa,0xf0f00000f0f0000,0x3f3f3f003f3f3f00,0xffffaaaaffffaaaa,0xaaaaaa00aaaaaa00,0x5f005f005f00ff00,0x2222888822228888,0x3333333333003300,0xaaaaaaaa22222222,0xdddd8888dddd8888,0x5f00ff005f00ff00,0xf000f000f000f00],[0xa0f0a0f0a0f0a0f0,0x7f7f00007f7f0000,0x3333333322222222,0xbbbbbbbbaaaaaaaa,0xff0000ffff0000,0xecececececececec,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xb0b03030b0b03030,0xaaaa0000ffff0000,0x33330000ffff0000,0xa0aaaaa0a0aaaaa,0xaaaaaaaa0000aaaa,0xf0f0f0f00000f0f0,0xcceecceecceeccee,0xeaeaeaeaeaeaeaea],[0xaa22aa22aa22aa22,0x5555555555550000,0xcccc0c0ccccc0c0c,0xececececececcccc,0x8888222288882222,0xff33ffccff33ffcc,0x3030303020202020,0xffff000000ff0000,0xffa0ff00ffa0ff00,0xffff3030ffff3030,0xaa88aa88aa88aa88,0x8080c0c08080c0c0,0x4040404040404040,0xa8a8a8a8a8a8a8a8,0xc000c000c000c000,0xc0ffc0c0c0ffc0c0],[0xfcfcfcfcfcfccccc,0x8888888888880000,0xf000f00ff00ff00,0xf0f0f0f0f000f000,0x30b030b030b030b0,0xececccccececcccc,0xc0c08080c0c08080,0xff00ff0000000000,0xffff000033330000,0xdcdcdcdcdcdcdcdc,0xe0e0e0e0e0e0e0e0,0xa0ff0000a0ff0000,0x3030c0c03030c0c0,0xaaaa0000eeeecccc,0xffff8080ffff8080,0xf3f3000033330000],[0x88008800880088,0x888800008888,0xff550000ff550000,0xf0f0a0a0f0f0a0a0,0xf0f0f000f0f0f0,0xcfcfcf00cfcfcf00,0x22aa220022aa2200,0xffffffff88880000,0xeeaacc00eeaacc00,0xff00ff88ff00ff88,0xdddddddddddd0000,0x22aa222222aa2222,0x7070303070703030,0xcf00cf00cf00ff00,0xc0c0000cccc0000,0xffff0000ff000000],[0xf000f0f0f000f0f0,0x5500ff005500ff00,0xcc80cc80cc80cc80,0x303030303030f0f0,0x3030303070707070,0xc0c00000c0c0,0xcccc00cccccc00cc,0xcccc4444cccc4444,0xc000c000c000c0,0x44cc44cc44cc44cc,0xcccccc00cccccc,0xfffff0f0fffff0f0,0xfcfcfcfcececcccc,0xc0c03030c0c03030,0xbbbb8888bbbb8888,0x88888888ffff8888],[0xdd55cc00dd55cc00,0xffff5f00ffff5f00,0xc0c0c0c4c4c4c4c,0x3f003f007f007f00,0x88aa888888aa8888,0x55550000ffff0000,0xfcf0fcf0cc00cc00,0xf3f0f3f033003300,0xffffffff33330000,0xff00fff0ff00fff0,0xff00ff00ffffff00,0xff330000ff330000,0xf0f0f0f000f000f0,0xaaaaaaaaaa00aa00,0x303030f0303030f0,0x3030303030f030f0],[0x3030707030307070,0xf0f05050f0f05050,0xddddccccddddcccc,0xfcfcf0f0cccc0000,0xcccccccccccc,0xffffffff88888888,0xff30ff30ff30ff30,0xaa00aaaaaa00aaaa,0xfff0fff0ff00ff00,0xa0a0a0a0a0a0a0a,0xd8d8d8d8d8d8d8d8,0xaaaaaa00aaaaaa,0x30f0300030f03000,0xc000f00cc00ff00,0xb3b38080b3b38080,0xff007700ff007700],[0xff77ff00ff77ff00,0x7f0033007f003300,0xc0c0c0c0c0ccccc,0x88008800cc00cc00,0x6a6a6a6a6a6a6a6a,0xeeeeaaaaeeeeaaaa,0xffffffffcccc0000,0xff00ff00ff0000,0x5050000050500000,0xaaaa8080aaaa8080,0xffaa0000ffaa0000,0xf050f050f050f050,0x80c080c080c080c0,0xc0c0c0c0c000c000,0xff22ff22ff22ff22,0x2222000022220000],[0xcc000000cc0000,0xffccff00ffccff00,0xcccccccc00cc00cc,0xffffffff30303030,0xf8f8f8f8f8f8f8f8,0xffff5500ffff5500,0xc0c0c0c4c4ccccc,0xf000f005f00ff00,0xf3f3fcfc3333cccc,0x7f7f7f007f7f7f00,0xff888888ff888888,0x88ff000088ff0000,0xfff0fff0ffa0ffa0,0xff008800ff0088,0x7070707070700000,0xcc88cc00cc88cc00],[0xf000f000f00ff00,0xdd55dd55cc00cc00,0xc0ff0000c0ff0000,0x30ff000030ff0000,0xffffff0033333300,0x4444000044440000,0xc000c00cc00cc00,0x2f2f00002f2f0000,0xdddddd00dddddd00,0xd5d50000d5d50000,0xf0c0f0c0f0c0f0c0,0xff00ffaaff00ffaa,0x33ff33ff33ff0000,0x222222aa222222aa,0xcc4ccc4ccc4ccc4c,0xa0a08080a0a08080],[0x3070307030703070,0x7700330077003300,0x7755330077553300,0xaaaaaaaa00aa00aa,0xcfcfcfcfcfcf0000,0x3333333333330000,0xc080c080c080c080,0x88cc000088cc0000,0xbabababababababa,0xddddddddcccccccc,0xf0f0f0f030300000,0xccc0ccc0ccc0ccc,0xaaaaaaaa88888888,0xffffffffc0c0c0c0,0xddccddccddccddcc,0x50f050f050f050f0],[0xaa000000aa000000,0xcc000000cc000000,0x3300ff003300ff00,0xaaa0aaa0aaa0aaa,0xf00ff000f00ff00,0xf0f000f0f0f000f0,0xf0f0fff0f0f0fff0,0xf0f0f000f0f0f00,0x8080f0f08080f0f0,0xb3a0b3a0b3a03300,0x7777ffff00000000,0x3030c0c3333cccc,0xffffffff3333cccc,0x7f4c7f4c7f4c7f4c,0x5f5f5f5f5f5f0000,0x7777888877778888],[0x7777cccc7777cccc,0xf8f88888f8f88888,0xffc0ffc0ff80ff80,0xaa00aacceeccee,0x7300730073007300,0x3322330033223300,0x7700770033003300,0x88a888a888a888a8,0x33cc330033cc3300,0xcccc000000000000,0xcccc0000,0x3333ffff00000000,0xf0f0f0f0a0a08080,0xd0d00000d0d00000,0x8f8f00008f8f0000,0xd050d050d050d050],[0xdfdfccccdfdfcccc,0xd5d5c0c0d5d5c0c0,0x3f3f3f3f2a2a2a2a,0x3f3f3f3f3f3f0000,0x22a222a222a222a2,0xcc0ccccccc0ccccc,0x2222222222220000,0xcccc8080cccc8080,0x20a020a020a020a0,0xa0a02020a0a02020,0xa2a22222a2a22222,0x7030703070307030,0x5f5fffff00000000,0x7575000075750000,0xa0a0a0a020202020,0xf000f003f003f00],[0xf000f00cf00cf00,0x30f0303030f03030,0x4400cccc4400cccc,0xcc44cccccc44cccc,0x7050705070507050,0x3300330077007700,0x5555444455554444,0xcccc0000ffff0000,0x222222222222aaaa,0xf300f30033003300,0x330033003300ff00,0xffffffffa0a0a0a0,0xf0000000f00000,0xaa000000aa0000,0xfcfcfcfccccccccc,0xa000a000a000a000],[0xbbbbaaaabbbbaaaa,0xf0000000f0000000,0xccffcc00ccffcc,0xccccfcfcccccfcfc,0x30f030033ff3300,0xb0b0f0f0b0b0f0f0,0xf3f30c0c3333cccc,0xc00ff00cc00ff00,0x80ff808080ff8080,0xf0f08080f0f08080,0x5555ff005555ff00,0x2288228822882288,0x7373730073737300,0x3333330077777700,0x888888aa888888aa,0x7777770033333300],[0xf0f0f00ffffff00,0xf3f3f30033333300,0xf030f00ff33ff00,0x3f003f003f00ff00,0x2020f0f02020f0f0,0xff70ff70ff70ff70,0xf0f0f0f080808080,0x20aa20aa20aa20aa,0x7070000070700000,0x8888880088888800,0xeaeac0c0eaeac0c0,0xf0f00000a0a00000,0xf0f00005f5f0000,0xfcfcfcfcecececec,0x3f3f3f3f3f003f00,0xf030f0f0f030f0f0],[0xccffccffccff0000,0x2222222222aa22aa,0xffd0ffd0ffd0ffd0,0xffff2222ffff2222,0x80aa80aa80aa80aa,0x22ff222222ff2222,0x8888888888008800,0x80cc80cc80cc80cc,0x30ba30ba30ba30ba,0x80a080a080a080a0,0x30ff303030ff3030,0xa0a0a0a8a8a8a8a,0x7373000073730000,0xc040c040c040c040,0x7733000077330000,0xe0e0c0c0e0e0c0c0],[0xff22ff00ff22ff00,0xdd00ff00dd00ff00,0x7f003f007f003f00,0xcfcfcfcf8a8a8a8a,0x3333000077770000,0xffffccccffff8888,0x88880000cccc0000,0x7777000033330000,0xff00ffc0ff00ffc0,0xff003f00ff003f00,0x3f3fc0c03f3fc0c0,0xc0c0c000c0c0c000,0xa0a0a0a0a0aaaaa,0xaaeeaaeeaaeeaaee,0xccc0ccc0cc00cc00,0xf0f0000cfcf0000],[0xf0f00003f3f0000,0xc0c0cccc0000cccc,0xcc00cccc0000cccc,0xffff0000cccc0000,0xff00ff00ffccffcc,0xff0f0000ff0f0000,0xa000a000a000a0,0x44444444cccccccc,0xcc00cc00cccccccc,0x3030000030300000,0xfafafafafafafafa,0xbb00bb00bb00bb00,0xaaee00ccaaee00cc,0x8888f8f88888f8f8,0x77ff770077ff7700,0x3c3c3c3c3c3ccccc],[0x5f5f4c4c5f5f4c4c,0x7070700070707000,0x7070707070007000,0x7777777722220000,0x7070707020202020,0xc0ccccc4c4ccccc,0x7770770077707700,0x8080808080800000,0xd0d0d0d0d0d0f0f0,0xd0d0d0d0d0d00000,0xefaacf00efaacf00,0xdf55cf00df55cf00,0xeca0eca0eca0cc00,0xbfbf8080bfbf8080,0x33ff3300,0xffffffffcc000000],[0x33ffffff00000000,0xdd007700dd007700,0xcf003f00cf003f00,0xbbbbeeeebbbbeeee,0x1111444411114444,0x3333cccc00000000,0x3333cccc,0xcccc333300000000,0x8c8ccccc8c8ccccc,0xc0c0000cccc,0x707070707070f0f0,0x2a2a2a2a2a2aaaaa,0xffa0ffa0ffa0ff00,0x77000000770000,0x2222f2f22222f2f2,0x2222ff222222ff22],[0x8888ff888888ff88,0x88888888ff88ff88,0xd5d58080d5d58080,0xb8b8b8b8b8b8b8b8,0x80f080f080f080f0,0x6060606060606060,0x5050707050507070,0x70007000700070,0x8f008f008f008f00,0xaaaa2020aaaa2020,0xaaaaaaaa20202020,0xdd550000dd550000,0xff00cc00ff00cc,0x7733770077337700,0x7070f0f07070f0f0,0x6666000066660000],[0xdfdf8888dfdf8888,0xa0eca0eca0eca0ec,0x88f888f888f888f8,0xfcf0cc00fcf0cc00,0x80b080b080b080b0,0xaa22aa00aa22aa00,0xeeeeeeaaeeeeeeaa,0xc0c0c0ccc0ccc0c,0x22ee22ee22ee22ee,0xf0f0f0f020202020,0xd000d000d000d0,0xdddddddddd00dd00,0xcf8acf8acf8acf8a,0xbaba3030baba3030,0x8a8a00008a8a0000,0xbbaa3300bbaa3300],[0x7575303075753030,0xcfcfcfcfcf00cf00,0xa0a0a0a2a2a2a2a,0xf0303030f0303030,0x30303030f0f03030,0xff8cff8cff8cff8c,0x8c8c00008c8c0000,0x3f2a3f2a3f2a3f2a,0xd5c0d5c0d5c0d5c0,0x5500ddcc5500ddcc,0xcceecccccceecccc,0xcccccccc88880000,0x4040c0c04040c0c0,0x88cc888888cc8888,0x3f3f2a2a3f3f2a2a,0x3300770033007700],[0xffccffccff88ff88,0xcccc000088880000,0x7f407f407f407f40,0xc000c0c0c000c0c0,0xc0c0c0c00000c0c0,0xff0000ccffcccc,0xffffffff00cc00cc,0xff33ff3300000000,0xf0fcf0fc00cc00cc,0x303000033330000,0xf0f0fcfc0000cccc,0xffffffffcccccc00,0xfffff0f0ffffc0c0,0xa0a0a0a080808080,0xf0f00000c0c00000,0xfff0fff0ff30ff30],[0xf0f0000030300000,0xfffff0f0ffff3030,0xcc0000cccc0000,0x88888888,0xffcc0000ffcc0000,0xa0a00000a0a0,0xccccccccffffcccc,0xf0a0f0a0f0a0f0a0,0x3322332233223322,0xffffffff00aa00aa,0x3333222233332222,0xfffff0f0ffff0000,0xcccc0000cccccccc,0xccccffff00000000,0xffff00000000,0xff00ff00000000],[0xf500f500f500f500,0xa2a2a2a2a2a2a2a2,0x3c3c3c3c3c3c3c3c,0xc8c8c8c8c8c8c8c8,0xf5f0f5f0f5f0f5f0,0xff000f00ff000f00,0x7c7c7c7c7c7c7c7c,0x808080808080808,0xaaa0aaa0aaa0aaa0,0xccc0ccc0ccc0ccc0,0x8888a8a88888a8a8,0x8f888f888f88ff88,0x77ff770033ff3300,0x777788883333cccc,0x7777cccc3333cccc,0xf5f5f5f5a0a00000],[0xdd117744dd117744,0xf3f3cccc3333cccc,0xc3c3cccc3333cccc,0x7f337f007f337f00,0xffff7f00ffff7f00,0xdd558800dd558800,0xccff8888ccff8888,0x6666660066666600,0xeca0cc00eca0cc00,0xdf5fcc00df5fcc00,0x8f8f8888dfdf8888,0xccfcccfcccecccec,0xcc0ccc0ccc4ccc4c,0x8f888f88df88df88,0xffff0f00ffff5f00,0xf0ff0000a0ff0000],[0xfcfcccccececcccc,0xfff0ff00ffa0ff00,0xf00ff005f00ff00,0x7777707077772020,0x1155110011551100,0xaaee0000aaee0000,0xacacccccacaccccc,0x2020202020200000,0x88aa88aa88aa00aa,0xecececececec0000,0xb3b3b3b3b3b30000,0xdd55dd55dd550000,0x7755775577550000,0x223388cc223388cc,0x7733ddcc7733ddcc,0xcf00cf00df00df00],[0xffff3030ffff2020,0xc0ffc0ffc0ff0000,0x33cc33cc,0xf3fcf3fc33cc33cc,0x30c030c33cc33cc,0x22aa88aa22aa88aa,0xf3f3f3f033333300,0x8a8a8a8a8a8aaaaa,0xcfcccfcccfccffcc,0xff880000ff880000,0x6e6e6e6e6e6e6e6e,0x7f7f7f7f7f007f00,0x7f7f7f7f7f7f0000,0xdfdf0000dfdf0000,0xf080f080f080f080,0x2020707020207070],[0x7000700070007000,0xffff7070ffff7070,0x707000007070,0x70f070f070f070f0,0x7788778877887788,0x50d050d050d050d0,0x55dd000055dd0000,0xff770000ff770000,0xd0d05050d0d05050,0x5050d0d05050d0d0,0xffffffff22220000,0x9090909090909090,0x6600660066006600,0x66006600660066,0x666600006666,0x9999000099990000],[0xe0e00000e0e00000,0x1f1f00001f1f0000,0x1010f0f01010f0f0,0xeeee0e0eeeee0e0e,0xeeeeee00eeeeee00,0xeeee00eeeeee00ee,0xeca0eca0eca0eca0,0xececa0a0ececa0a0,0xa0a0ececa0a0ecec,0xa0a0a0a0ecececec,0x5f5f5f005f5f5f00,0xa0a0ffa0a0a0ffa0,0xdc50dc50dc50dc50,0x50dc50dc50dc50dc,0xdcdc5050dcdc5050,0xafaf8c8cafaf8c8c],[0x5050dcdc5050dcdc,0xafafaf00afafaf00,0x5050ff505050ff50,0xf0f0f0f0a0a0000,0x55dd00cc55dd00cc,0x33ff33ff22aa22aa,0xff33ff33aa22aa22,0x3333ffff2222aaaa,0xffffccccaaaa8888,0xffff3333aaaa2222,0xffff0f0faaaa0a0a,0xf000f000a000a000,0xf000f000a000a0,0xf000f005f005f00,0xfffff0f0ffffa0a0,0xf0f00000a0a0],[0xffffff00aaaaaa00,0xffff00ffaaaa00aa,0xf0f05050f0f0,0xf3f03300f3f03300,0xb0b08080b0b08080,0x5511550055115500,0xeeaeeeaeeeaeeeae,0x2222220022222200,0x808080f0808080f0,0x505050f0505050f0,0x5050f0505050f050,0x8080808080f080f0,0x808080808080f0f0,0xf020f020f020f020,0x20f020f020f020f0,0xf0f02020f0f02020],[0xd000d000d000d000,0x2f002f002f002f00,0xffffd0d0ffffd0d0,0xd0d00000d0d0,0xaaaaaaaa80808080,0xffddff00ffddff00,0x202020f0202020f0,0x2020202020f020f0,0x202020202020f0f0,0xffb0ffb0ffb0ffb0,0xbbbbbb00bbbbbb00,0x6c6c6c6c6c6c6c6c,0xb3b30000b3b30000,0xccecccecccecccec,0xff55ff55cc44cc44,0x5555ffff4444cccc],[0xbaba0000baba0000,0xff303030ff303030,0xa0ffa0a0a0ffa0a0,0xa000a0a0a000a0a0,0xa0a0a0a0a000a000,0x5f5f5f5f5f005f00,0x4444cc444444cc44,0x8c008c008c008c00,0x8c008c008c008c,0xffff8c8cffff8c8c,0x8c8c00008c8c,0x7350735073507350,0xb030b030b030b030,0xa000f0f0a000f0f0,0xffff88ccffff88cc,0x88cc000088cc],[0x4c0c4c0c4c0c4c0c,0x4c0ccccc4c0ccccc,0xb0f03030b0f03030,0xeeffcccceeffcccc,0x2233000022330000,0xddcc5500ddcc5500,0xaaff88ccaaff88cc,0x7733550077335500,0x6666cccc6666cccc,0x7755775533003300,0x5544ffcc5544ffcc,0xccff88aaccff88aa,0x33ff22aa33ff22aa,0xc0c4c4c0c0c4c4c,0x3030b0b03030b0b0,0xff80ffc0ff80ffc0],[0x8800cc008800cc00,0xff88ffccff88ffcc,0x8800cc008800cc,0x4c4c0c0c4c4c0c0c,0x20a030f020a030f0,0x80a0c0f080a0c0f0,0xaa88ffccaa88ffcc,0xffffc0c0ffff8080,0x30f030f020a020a0,0xc0f0c0f080a080a0,0xf0f0c0c0a0a08080,0xf0f03030a0a02020,0xcc00cc0088008800,0xcc00cc00880088,0xcccc00008888,0xc0c0cccc8080cccc],[0xff88ff88ffccffcc,0x88008800cc00cc,0xffff8888ffffcccc,0x88880000cccc,0xcc44cc44cc00cc00,0x4444cccc0000cccc,0x55dd55dd00cc00cc,0xdddd5555cccc0000,0x5555dddd0000cccc,0xeaea0000eaea0000,0xffc0c0c0ffc0c0c0,0xbfbf0000bfbf0000,0x2aaa2aaa2aaa2aaa,0x3fff00003fff0000,0xffc00000ffc00000,0x5555404055554040],[0xffff00003f3f0000,0x3fc03fc03fc03fc0,0xff3f0000ff3f0000,0x3f3fcccc3f3fcccc,0x3030f0303030f030,0x30303030f030f030,0xc000f0f0c000f0f0,0x30f030f030f00000,0xf0cffcc0f0cffcc,0xf0c0f0cffccffcc,0xffccffccffcc,0xffccffcc0000ffcc,0x33333300ffffff00,0xff0fff00ffffff00,0xc0f0c0f0c0f00000,0xf000000ff0000],[0xf0f0f0f0c0c00000,0x3300cc003300cc00,0xf0f0c0cffffcccc,0x5f007f005f007f00,0x3f330f00ff33ff00,0xffffff00cccccc00,0xf000f000c000c000,0xfff0fff0ffc0ffc0,0xf000f000c000c0,0xf0f00000c0c0,0xf000f00030003000,0xf000f000300030,0xf0f000003030,0xcccccc00ffffff00,0xc444c444c444c444,0xc8c88888c8c88888],[0x3c3ccccc3c3ccccc,0xcf00ff00cf00ff00,0xccccccccc0c00000,0xff0cff0cffccffcc,0xc000c00cc00cc,0xffff0c0cffffcccc,0xfff3ff00ff33ff00,0x3330333033003300,0xcfcfccccffffcccc,0xf0fff0f000ff0000,0x4444440044444400,0xcccccc0000000000,0xcccccc00,0x333333ff00000000,0xccffccccffffcccc,0x33000033330000],[0xc4c4c4c4c4c44444,0xa8a8a8a8a8a88888,0xa0aaa0aaa0aa00aa,0x8080000080800000,0xeecceecceecceecc,0xcccceeeecccceeee,0xbb88bb88bb88bb88,0x7777444477774444,0xff00ff00cc00cc,0x8800888888008888,0xeeee2222eeee2222,0xffffffff22222222,0x22f222f222f222f2,0xf2f22222f2f22222,0x22222222ff22ff22,0x22222222ffff2222],[0xb0b00000b0b00000,0x4f4f00004f4f0000,0xff44ff44ff44ff44,0xa0a0a0a0,0xffccccccffcccccc,0x40c040c040c040c0,0xeac0eac0eac0eac0,0xba30ba30ba30ba30,0xcc880000cc880000,0x3377000033770000,0xcc440000cc440000,0x33bb000033bb0000,0xc0eac0eac0eac0ea,0xa0f00000a0f00000,0x5000f0f05000f0f0,0x7530753075307530],[0x3333333322220000,0x2a2a00002a2a0000,0xaaffaaaaaaffaaaa,0xcfcf8a8acfcf8a8a,0xff00aa00ff00aa,0xc0c04040c0c04040,0xc0c0eaeac0c0eaea,0x3030baba3030baba,0xff55ff00ff55ff00,0xff55ff55ff00ff00,0xaa80aa80aa80aa80,0xaa2aaa2aaa2aaa2a,0x2a2aaaaa2a2aaaaa,0x8080aaaa8080aaaa,0xc0c0ffc0c0c0ffc0,0xc0c000c0c0c000c0],[0xc0c0c0c0ffc0ffc0,0xc0c0c0c000c000c0,0xc0c0c0c0ffffc0c0,0xaa20aa20aa20aa20,0xff30ff00ff30ff00,0x2020aaaa2020aaaa,0x3030ff303030ff30,0x30303030ff30ff30,0x30303030ffff3030,0x30f0000030f00000,0xffccffccff00ff00,0xffffff00ff00ff00,0x7755000077550000,0xc0f00000c0f00000,0xff00ffffff00ff00,0xffff3333cccc0000],[0xcccc0000cc000000,0xffffcccccccccccc,0xaa00aa88aa00aa88,0x33f3000033f30000,0xfafaaaaafafaaaaa,0xccc0cc00ccc0cc00,0xfffffffff0f00000,0xccccffccccccffcc,0xff00ffff00000000,0x3333000033ff0000,0x33ff000033330000,0x88888888aaaa8888,0xaa0aaa0aaa0aaa0a,0xffffececffffecec,0x4c4c00004c4c,0x5f0000005f00],[0x5700570057005700,0xf2f2f2f2f2f2f2f2,0x3232323232323232,0x5454545454545454,0xf300f300f300f300,0x5fff00005fff0000,0x50f0f0f050f0f0f0,0x3f00ff003f00ff00,0x30f0f0f030f0f0f0,0xaf00af00af00af00,0xaa00ff00aa00ff00,0xfff0f0f0fff0f0f0,0xfaaaf000faaaf000,0xfffff000fffff000,0xf0000000f000,0xfa00fa00fa00fa00],[0xfa00fa00fa00fa,0xfafa0000fafa,0xffff0a0affff0a0a,0xffff0c0cffff0c0c,0xfcf0fcf0fcf0fcf0,0xffffcc00ffffcc00,0x5550555055505550,0xfff00000fff0,0xffff0f00ffff0f00,0x5555550055555500,0x7c7c7c7c7c7ccccc,0xa8a8a8a8ececcccc,0x5f555f555f00ff00,0x88007700cc003300,0x88003300cc003300,0x6666888866668888],[0x9999666699996666,0xfcf0f3f0cc003300,0xcccc33333333cccc,0xc000300cc003300,0xfc00f300cc003300,0xc003300cc003300,0xc00f300cc003300,0x3c003300cc003300,0x4c007f004c007f00,0x8f708f708f708f70,0xdf558f00df558f00,0x8f8f70708f8f7070,0x7700880077008800,0x8800770088007700,0xf0f06060f0f06060,0xf0f09090f0f09090],[0x606666606066666,0x6600666666006666,0x9f9f88889f9f8888,0xdfdfdf88dfdfdf88,0x5757575757570000,0xdfdfdfdfdfdf8888,0x7770777077207720,0x2a2a2a2a2a2a0a0a,0x22aa22aa22aa00aa,0x2fd02fd02fd02fd0,0x2f2fd0d02f2fd0d0,0x8a8a8a8a8a8a0a0a,0x2f222f222f22ff22,0xa8a8a8a8a8a80000,0x2080208020802080,0x20a0200020a02000],[0x2020808020208080,0x8080202080802020,0x738c738c738c738c,0x73738c8c73738c8c,0x238c238c238c238c,0x23af230023af2300,0x7373dcdc7373dcdc,0x23238c8c23238c8c,0x773388cc773388cc,0x7733cccc7733cccc,0x6633cccc6633cccc,0x778833cc778833cc,0x228833cc228833cc,0x33cc33cc22882288,0x3333cccc22228888,0xcccc333388882222],[0x33cc33cc77887788,0x3333cccc77778888,0x3c3c3c3c6c6c6c6c,0x7788778833cc33cc,0x2288228833cc33cc,0x22aa220033ff3300,0x7777dddd3333cccc,0x222288883333cccc,0xf0f0f0f030303000,0xd070d070d070d070,0x2a8a2a8a2a8a2a8a,0xf0f0f0f0c030c030,0x2288220022882200,0x882288aa882288aa,0xeca0cc80eca0cc80,0x330f330033ff3300],[0xd050d0f0d050d0f0,0xf0f0f0f0c000c0f0,0xf3fff3f033ff3300,0xd0d07070d0d07070,0xff22ff88ff22ff88,0xee00bb00ee00bb00,0x7070d0d07070d0d0,0x8a8a2a2a8a8a2a2a,0xff30ffc0ff30ffc0,0x2a2a8a8a2a2a8a8a,0x88aa22aa88aa22aa,0xeeaabbaaeeaabbaa,0xffffffffcc003300,0x33ffccff00000000,0xcc003300ff00ff00,0xf0f0f0f03030c0c0],[0xf0f0f0f0c0c03030,0xff00ff00cc003300,0xf000f005f007f00,0xaa88aa88aa22aa22,0xaaaa8888aaaa2222,0xcccccc0033333300,0x33ff3333ccffcccc,0xff00ff03fc03fc0,0xf0ff0f03f3fc0c0,0xff00ff0cf30cf30,0xf0ff0f0cfcf3030,0xa8ff0000a8ff0000,0xf30cf30c33cc33cc,0xf3fff30033ff3300,0x666666aa666666aa,0x333333ffcccccc00],[0xa0ffa0a0a0ff0000,0xc0ffc0c0c0ff0000,0x30ff303030ff0000,0xcc33cccc3333cccc,0x7f7f7f7f2a2a2a2a,0x80ff000080ff0000,0xff808080ff808080,0xaaaa8a8aaaaa8a8a,0x7040704070407040,0x8f8f8f008f8f8f00,0x8f8f8f8f8f008f00,0x8f8f8f8f8f8f0000,0x66ee66ee66ee66ee,0xd850d850d850d850,0x77ff77ff22aa22aa,0x77ff77ff77ff0000],[0x3388338833883388,0xee66ee66ee66ee66,0x50d850d850d850d8,0x55dd008855dd0088,0xff77ff77aa22aa22,0x88ff88cc88ff88cc,0xf7f07700f7f07700,0x88ff88ff88ff0000,0x6666eeee6666eeee,0xd8d85050d8d85050,0x7777ffff2222aaaa,0xeeee8888eeee8888,0xafaf8888afaf8888,0xffff8888aaaa8888,0xeeee6666eeee6666,0x5050d8d85050d8d8],[0xffff7777aaaa2222,0x2727000027270000,0x7777000022220000,0xfff0fff0ff80ff80,0xff66ff66ff66ff66,0x9900990099009900,0xffff6666ffff6666,0x7720772077207720,0x6464646464646464,0xdf88df88df88df88,0x7777202077772020,0xd8d80000d8d80000,0x7722770077227700,0xd8d8f8f8d8d8f8f8,0xd0d08080d0d08080,0xffddff88ffddff88],[0x2200770022007700,0x80808080d0d0d0d0,0x88880000dddd0000,0xf8f8f8f8a8a8a8a8,0x7740774077407740,0xbfbf8888bfbf8888,0x7700774477007744,0x8fff88888fff8888,0x88f8888888f88888,0x7700777077007770,0x707070f0707070f0,0x80f0808080f08080,0x70f0707070f07070,0x7070707070f070f0,0x7700770077000000,0x880088008800ff00],[0x88ff88ff88ff8888,0x7700770077777700,0x20e020e020e020e0,0xd010d010d010d010,0xe0e02020e0e02020,0x22e222e222e222e2,0xe2e22222e2e22222,0x22ee222222ee2222,0xdfdfdf00dfdfdf00,0xdfdfdfdfdf00df00,0xdfdfdfdfdfdf0000,0xd0d0d000d0d0d000,0x2f2f2f002f2f2f00,0xd0d0d0d0d000d000,0x2f2f2f2f2f002f00,0x2f2f2f2f2f2f0000],[0xfdf0dd00fdf0dd00,0x22ff22ff22ff0000,0xdd80dd80dd80dd80,0x7f7f22227f7f2222,0xdd88dd00dd88dd00,0x22f2222222f22222,0xddd0dd00ddd0dd00,0x20f0202020f02020,0x220022002200ff00,0xffff4f00ffff4f00,0xb0ff0000b0ff0000,0xffb0ff00ffb0ff00,0x4f00ff004f00ff00,0x7f447f447f447f44,0xbbbb8080bbbb8080,0x7f207f207f207f20],[0xdf80df80df80df80,0x7f7f20207f7f2020,0xdfdf8080dfdf8080,0x7f2a7f2a7f2a7f2a,0xdf8adf8adf8adf8a,0x7575202075752020,0x5fa05fa05fa05fa0,0xcf80cf80cf80cf80,0x222a222a222a222a,0x7f307f307f307f30,0x5f5fa0a05f5fa0a0,0xb3003300b3003300,0xb3a03300b3a03300,0xcfcf8080cfcf8080,0x2a2a22222a2a2222,0x7f7f30307f7f3030],[0x8a8a88888a8a8888,0xff80ffccff80ffcc,0x7f5f33007f5f3300,0x808080cc808080cc,0x202020a0202020a0,0x8080cc808080cc80,0x4c4ccc4c4c4ccc4c,0x80cc808080cc8080,0x20a0202020a02020,0x8080808080cc80cc,0x2020202020a020a0,0x80808080cc80cc80,0x4c4c4c4ccc4ccc4c,0x808080808080cccc,0xececececececa0a0,0x202020202020a0a0],[0x80808080cccc8080,0xdcdcdc00dcdcdc00,0xff00ff8cff00ff8c,0xff007300ff007300,0x8c8c8c008c8c8c00,0x8cff8c8c8cff8c8c,0xdcdcdc50dcdcdc50,0x7373735073737350,0x8caf8c8c8caf8c8c,0xdc50dcdcdc50dcdc,0xb030f0f0b030f0f0,0x8c0ccccc8c0ccccc,0x70f0303070f03030,0xc8c08800c8c08800,0xf050f050c040c040,0xf050f05030103010],[0xf0faf0fac0eac0ea,0xf0faf0fa30ba30ba,0x80c0cccc80c0cccc,0xa0f080c0a0f080c0,0xa0f02030a0f02030,0xe0f0c0c0e0f0c0c0,0xecfcccccecfccccc,0xbaff3030baff3030,0xaaff2030aaff2030,0xa8fc88cca8fc88cc,0x5d0cddcc5d0cddcc,0x7777ffff22220000,0xddddffff88880000,0x55aaff0055aaff00,0x55ffffff00aa0000,0xff55ffffaa000000],[0xbfaa3f00bfaa3f00,0xe0a0c000e0a0c000,0xb0a03000b0a03000,0xc0ff80aac0ff80aa,0x3f007f003f007f00,0x30ff20aa30ff20aa,0x30f020a030f020a0,0xc0f080a0c0f080a0,0xc0f080f0c0f080f0,0x80f0c0f080f0c0f0,0x88f8ccfc88f8ccfc,0xf8f8ccccf8f8cccc,0x88ffcccc88ffcccc,0x7f553f007f553f00,0xdfdf8a8adfdf8a8a,0xd050c000d050c000],[0x7050300070503000,0x88a8ccfc88a8ccfc,0xdd5dcc0cdd5dcc0c,0xa8a8cccca8a8cccc,0x5d5dcccc5d5dcccc,0x88aacccc88aacccc,0xdd55ccccdd55cccc,0x7575757520202020,0xff00ffccff00ff88,0xff003300ff007700,0xcccccc0088888800,0xccffcccc88ff8888,0xcccccc00dddddd00,0xccfcccfc88a888a8,0x33f333f322a222a2,0xfcfccccca8a88888],[0xf3f33333a2a22222,0xccc0ccc0cc80cc80,0x3330333033203320,0xcfcccfccdfccdfcc,0xc0ccc0cc80cc80cc,0xccccc0c0cccc8080,0x3333303033332020,0xcfcfccccdfdfcccc,0x333333ff222222aa,0xccccccff888888aa,0xccffcccc88aa8888,0x33ff333322aa2222,0xf0f03030b0b03030,0xdddddd00cccccc00,0xff00ff88ff00ffcc,0xff007700ff003300],[0xff77ff00ff33ff00,0x8800ff00cc00ff00,0x88888800cccccc00,0x88ff8888ccffcccc,0xdddddd55cccccc00,0x7777775533333300,0x88aa8888ccffcccc,0xdd55ddddcc00cccc,0x2aea2aea2aea2aea,0xd5d5d500d5d5d500,0xd5d5d5d5d500d500,0xd5d5d5d5d5d50000,0x7340734073407340,0xbfbf8c8cbfbf8c8c,0x44444c4c44444c4c,0xffffff003f3f3f00],[0xff0000c0ffc0c0,0x808080aa808080aa,0xffffffff3f3f3f00,0x7575750075757500,0x7575757575007500,0x7575757575750000,0x30ff30ff30ff0000,0x202020aa202020aa,0xbbeebbeebbeebbee,0x1144114411441144,0x8822882288228822,0x30c030c030c030c0,0xc030c030c030c030,0x33cc000033cc0000,0xcc330000cc330000,0x33cc33cc00000000],[0xffffffff33cc33cc,0xcc33cc3300000000,0x30f000033ff0000,0x33ff330000000000,0xf3f0000033000000,0xc0f0000ccff0000,0x6666aaaa6666aaaa,0xbbbbccccbbbbcccc,0x33ccff0033ccff00,0x33ffcccc33ffcccc,0x3333ffffcccc0000,0x3333ccccffffcccc,0xffffcccc3333cccc,0x3000f003300ff00,0xa0f080f0a0f080f0,0xf000f0cff00ffcc],[0xf00cfccff00ffcc,0xcc0000ffff0000,0xfcf0fff0cc00ff00,0xf000f00cf00ff00,0xf300f00033000000,0xfff3fff0ff33ff00,0xccc0fff0cc00ff00,0x33003300cc00cc00,0xff33ff33ffccffcc,0x33003300cc00cc,0xcc00cc0033003300,0x33330000cccc0000,0xffff3333ffffcccc,0x33330000cccc,0xcccc000033330000,0xf555f555c444c444],[0xffa0ffa0ff80ff80,0x5f005f007f007f00,0xaaaaa0a0aaaa8080,0xff00fff0ff00ffc0,0xff000f00ff003f00,0xf0f0f000c0c0c000,0xf0f0f003f3f3f00,0xfff0ff00ff30ff00,0xf00ff00cf00ff00,0xaaaaa0a0aaaa2020,0xf0f0f00030303000,0xf0f0f00cfcfcf00,0xaaa0aaaceeeceee,0x8808cccc8808cccc,0x5a5aaaaa5a5aaaaa,0x5c5ccccc5c5ccccc],[0x5700770057007700,0x5757000057570000,0xffffffffa8a88888,0xff0ff000ff0ff00,0xc0ccccccc0ccccc,0xfcfcfc00cccccc00,0xf3ff000033ff0000,0xcff0000ccff0000,0xaaaaa2a2aaaa2222,0xff00ff0cff00ffcc,0xff00f300ff003300,0xc0c0c00cccccc00,0xc0cff0cccccffcc,0xcff0c0cccffcccc,0x8a8a8888aaaa8888,0xff03ff00ff33ff00],[0xfc00ff00cc00ff00,0xffc0ffccff00ffcc,0x3f003300ff003300,0xcc0ccc00cccccc00,0x3303330033333300,0xcccfccccccffcccc,0xccc0cccccc00cccc,0xfcfcfcf0cccccc00,0xc0c0f0cccccffcc,0xfcfcf0fccccc00cc,0xc0f0c0cccffcccc,0xfcf0fcfccc00cccc,0x8c8c8c0c8c8c8c0c,0xd0d0d050d0d0d050,0xb0b0b0f0b0b0b0f0,0x7070705070707050],[0xb0b030b0b0b030b0,0xb030b0b0b030b0b0,0x8c0c8c8c8c0c8c8c,0x7050707070507070,0xd050d0d0d050d0d0,0x88aa8888aaaa8888,0xd0d0d0d0d050d050,0x7070707070507050,0xf0f0303030f03030,0xd0d0d0d0d0d05050,0xc0f0c0f0c0f000f0,0x7070707070705050,0xcecececececeeeee,0xa2a2a2a2a2a22222,0xff30ff30ff30ff00,0xc0ccc0ccc0cc00cc],[0xffffffff80808080,0xffffffff70707070,0x70707070,0x77ff000077ff0000,0xf070f070f070f070,0xff88ff00ff88ff00,0xf0f07070f0f07070,0xff00ff00880088,0xffff000088880000,0xf0f0f0f070707070,0xff00ff00ff88ff88,0xffff000077770000,0xf888f888f888f888,0x8808880888088808,0x808888808088888,0x8888080888880808],[0x8888008888880088,0x8888888800880088,0x8888888800008888,0xee22ee22ee22ee22,0x2222eeee2222eeee,0xee0eee0eee0eee0e,0xe0eeeee0e0eeeee,0xee00eeeeee00eeee,0xffffffffd0d0d0d0,0xd0d0d0d0,0xff220000ff220000,0xdd000000dd0000,0x22ff000022ff0000,0xd0d0f0f0d0d0f0f0,0xff002200ff0022,0xff00ff00220022],[0xffff000022220000,0xf222f222f222f222,0xff222222ff222222,0xb000b000b000b000,0xb000b000b000b0,0x4f004f004f004f00,0xffffb0b0ffffb0b0,0xb0b00000b0b0,0x4040f0f04040f0f0,0xeeee4444eeee4444,0x44f444f444f444f4,0xf4f44444f4f44444,0x4444f4f44444f4f4,0x4444ff444444ff44,0x44ff444444ff4444,0xecec0000ecec0000],[0x4c4c00004c4c0000,0x3320332033203320,0xdfccdfccdfccdfcc,0x3333202033332020,0xcccccccc80808080,0x3333333320202020,0xa080a080a080a080,0x5f4c5f4c5f4c5f4c,0xa020a020a020a020,0xb3a0b3a0b3a0b3a0,0x2020a0a02020a0a0,0xb3b3a0a0b3b3a0a0,0x8080a0a08080a0a0,0x5f5f5f5f4c4c4c4c,0xa0a0a000a0a0a000,0xa0a000a0a0a000a0],[0xa0a0a0a0ffa0ffa0,0xa0a0a0a000a000a0,0xa0a0a0a0ffffa0a0,0xa0a0a0a00000a0a0,0xdcdc0000dcdc0000,0xcc40cc40cc40cc40,0x4040cccc4040cccc,0xfafa5050fafa5050,0xaf8caf8caf8caf8c,0x7373505073735050,0x50ff505050ff5050,0xe0c0e0c0e0c0e0c0,0xeecc0000eecc0000,0x44cc000044cc0000,0xbb330000bb330000,0x8c0c8c0c8c0c8c0c],[0x50f0000050f00000,0xaf0f0000af0f0000,0x8800cccc8800cccc,0xeeccaa00eeccaa00,0x55ff44cc55ff44cc,0xaa00eeccaa00eecc,0xbb33aa00bb33aa00,0x55ff55ff44cc44cc,0xaa00aa00eecceecc,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff55ff55ff0000,0xaa00aa00ffffaa00,0xc0d0c0d0c0d0c0d0,0xccdd0000ccdd0000,0x3322ffaa3322ffaa],[0xcc88ffaacc88ffaa,0xf0a00000f0a00000,0xf0affaa0f0affaa,0xc0e0c0e0c0e0c0e0,0xccee0000ccee0000,0xffffffffcc44cc44,0xcc44cc44,0xf0500000f0500000,0xccee00aaccee00aa,0x33bb00aa33bb00aa,0xf0fa00aaf0fa00aa,0xaa00aaffff00aa,0xd0c0d0c0d0c0d0c0,0xddcc0000ddcc0000,0x2030203020302030,0x5f0f00005f0f0000],[0xf5f05500f5f05500,0x5500f5f05500f5f0,0x8c8c0c0c8c8c0c0c,0xffffffffaa000000,0xffffffff00aa0000,0xffff5555aaaa0000,0x22aa000022aa0000,0xaa880000aa880000,0xaa220000aa220000,0x88aa000088aa0000,0xaaaa000088880000,0xaaaa000022220000,0xaafa00f0aafa00f0,0xaa0a0000aa0a0000,0xaaaa0000aa000000,0x5555ffff5500ff00],[0xaaaa0000ffaaff00,0xaaaa000000aa0000,0xcc008800cc008800,0xc0c0d0d0c0c0d0d0,0x3030202030302020,0xcc00cc44cc00cc44,0xc0c0e0e0c0c0e0e0,0xc0c8c8c0c0c8c8c,0xcc00cc88cc00cc88,0xcc00eeaacc00eeaa,0x3300bbaa3300bbaa,0xffff5555cccc4444,0xaaaacccceeee,0xaaaaff00ffaa,0xd0d0c0c0d0d0c0c0,0x2020303020203030],[0xcc44cc00cc44cc00,0x55f500f055f500f0,0xeeee0000cccc0000,0xbbbb000033330000,0xcc88cc88cc00cc00,0x8888cccc0000cccc,0xffccffccaa88aa88,0xccffccff88aa88aa,0xccccffff8888aaaa,0xc0c0c0c0d0d0d0d0,0xcccc0000dddd0000,0xff0fff0faa0aaa0a,0xf0fffff0a0aaaaa,0xff00ffffaa00aaaa,0xcc00cc00cc44cc44,0xcccc4444cccc],[0xdddd0000cccc0000,0xaa88aa88ffccffcc,0xaaaa8888ffffcccc,0x7777555533330000,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x55ff555500ff0000,0xff2aff2aff2aff2a,0xd500d500d500d500,0xffff2a2affff2a2a,0xffffffff2a2a2a2a,0xaaaa2a2aaaaa2a2a,0xffffffff3f3f0000,0xffff0000c0c00000,0xaaaaaaaa2a2a2a2a,0xc0c0c000c0c0c0],[0xff8aff8aff8aff8a,0x7500750075007500,0xffff8a8affff8a8a,0xffffffff8a8a8a8a,0xff300000ff300000,0xaa8aaa8aaa8aaa8a,0x8a8aaaaa8a8aaaaa,0xffff000030300000,0xfcfc3030fcfc3030,0xffff22aaffff22aa,0xffffffff22aa22aa,0x1050105010501050,0x8a0a8a0a8a0a8a0a,0x30f0000030f0,0xcf0f0000cf0f0000,0x30f030f0],[0x8800aaaa8800aaaa,0x33ff00cc33ff00cc,0x33ff33ff00cc00cc,0xff33ff33cc00cc00,0xcc00fcf0cc00fcf0,0xffffcc00cc00cc00,0xcc00cc00ffffcc00,0xcc00ffffcc00cc00,0x5070507050705070,0x5577000055770000,0x3300ffcc3300ffcc,0x33003300ffccffcc,0xffccffcc33003300,0xf0c00000f0c00000,0xaa88aaaaaa88aaaa,0xf0300000f0300000],[0xaa22aaaaaa22aaaa,0xf0fc00ccf0fc00cc,0xffff00cc00cc00cc,0xcc00ccffff00cc,0xffff88aaffff88aa,0xffffffff88aa88aa,0x2a0a2a0a2a0a2a0a,0x4050405040504050,0xc0f00000c0f0,0x3f0f00003f0f0000,0xc0f0c0f0,0x2200aaaa2200aaaa,0x3000f0f03000f0f0,0x3300f3f03300f3f0,0xffff330033003300,0x33003300ffff3300],[0x3300ffff33003300,0x8a8a0a0a8a8a0a0a,0x3030f0f0,0xaa88aa00aa88aa00,0x3333ffff0000cccc,0xccfc00f0ccfc00f0,0xcc0c0000cc0c0000,0xffccff00cccc0000,0x3333ffff3300ff00,0xcccc0000ffccff00,0xcccc000000cc0000,0xccff00ffcccc0000,0xcc000000cccc0000,0xaa008800aa008800,0x5500770055007700,0xaaaa888800000000],[0xffffffffaaaa8888,0xaaaa8888,0x5555777700000000,0x33330000ffffcccc,0xffffcccc33330000,0xa0a2a2a0a0a2a2a,0x5050404050504040,0xaa00aa22aa00aa22,0xff00ccffffcccc,0xffffcccc00ff00cc,0xa0a8a8a0a0a8a8a,0x5050101050501010,0x5500554455005544,0xff00ffcc00000000,0xff00ffcc,0xff00ffcc0000cccc],[0xccccff00ffcc,0x7070505070705050,0x2a2a0a0a2a2a0a0a,0xc0c0f0f0,0xff33ff0000000000,0xff33ff00,0x33f300f033f300f0,0xff33ff0033330000,0xccccffffcc00ff00,0x33330000ff33ff00,0x33ff00ff33330000,0xccccffcc0000ff00,0xccffcccc00ff0000,0xff0fff0fcc0ccc0c,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c],[0xffff00ffcccc00cc,0xff00ffffcc00cccc,0xaa00aa00aa22aa22,0xaaaa2222aaaa,0xf0f03030f0f0,0xaa00aa00aa88aa88,0xaaaa8888aaaa,0xf0f0c0c0f0f0,0xf000f0ccfcccfc,0xf0f00000fcfccccc,0xf0f0ccccfcfc,0xff00ccccffcc,0x3333ff330000ff00,0x33ff333300ff0000,0xf5550000f5550000,0xa888a888a888a888],[0xfccc0000fccc0000,0xa222a222a222a222,0xf3330000f3330000,0xa000aaaaa000aaaa,0xc000ccccc000cccc,0x88c888c888c888c8,0x2232223222322232,0x44c444c444c444c4,0x55f5000055f50000,0xccfc0000ccfc0000,0xffffffffcc0ccc0c,0xaa0aaaaaaa0aaaaa,0xf000f0ffff00f0,0x3232222232322222,0xc4c44444c4c44444,0xdcdcccccdcdccccc],[0x5454444454544444,0xaeaeeeeeaeaeeeee,0x3330330033303300,0xaaa0aa00aaa0aa00,0xccfcccccccfccccc,0xaaaaaaaaa0a00000,0x5555555550500000,0x3333333330300000,0xf0f00000f0000000,0xf0fffff0f00ff00,0xf0f00000fff0ff00,0xf0f0000000f00000,0x4444c4c44444c4c4,0xffffffffaaaa0a0a,0x5555f5f500000000,0x2222a2a22222a2a2],[0xffffffffcccc0c0c,0xaa00aaa0aa00aaa0,0xcc00ccc0cc00ccc0,0xf0f0ff00fff0,0xfcfc0000cccc0000,0xf000000ff000000,0xf000ff000000ff00,0xf0f0fff00000ff00,0xcc444444cc444444,0xf0505050f0505050,0xaa888888aa888888,0xf0c0c0c0f0c0c0c0,0xaa222222aa222222,0xaa0a0a0aaa0a0a0a,0xcc0c0c0ccc0c0c0c,0x444444cc444444cc],[0xc0c0c0f0c0c0c0f0,0x8888aa888888aa88,0xc0c0f0c0c0c0f0c0,0x2222aa222222aa22,0xa0aaa0a0a0aaa0a,0xc0ccc0c0c0ccc0c,0x2233222222332222,0x44cc444444cc4444,0x50f0505050f05050,0xc0f0c0c0c0f0c0c0,0xeeaaeeeeeeaaeeee,0xffffffffcc00cccc,0x33ff333300000000,0xffcc0000cccc0000,0xff33000033330000,0x8888888888aa88aa],[0xc0c0c0c0c0f0c0f0,0xcccc0000ccff0000,0x88888888aa88aa88,0xc0c0c0c0f0c0f0c0,0xcccc0000ffcc0000,0x22222222aa22aa22,0x33330000ff330000,0xa0a0a0aaa0aaa0a,0xf0f0000ff0f0000,0xaaaaaa00aaaa,0xcccccc00cccc,0xf0f0f000f0f0,0xccff0000cccc0000,0xcccccc00cc00cc00,0xaa00aa00aa000000,0xcc00cc00cc000000],[0x888888888888aaaa,0xc0c0c0c0c0c0f0f0,0xf000f000f0000000,0xaa00aa00aa00aaaa,0xcc00cc00cc00cccc,0xc0c0c0c0f0f0c0c0,0x22222222aaaa2222,0xa0a0a0aaaaa0a0a,0xc0c0c0ccccc0c0c,0xaa00aa00aaaaaa00,0xcc00cc00cccccc00,0xcc00cccccc00cc00,0xee00ee00ee00ee,0x22002200220022,0xff50ff50ff50ff50,0xaaaa0000],[0xeeeeeeeecccccccc,0xffaaffaaff00ff00,0xff00ff00aa00aa,0x30003000300030,0x5544554455445544,0x33000000330000,0xffccffcc00000000,0xffccffcc,0xff33ff33ff00ff00,0xfcccfcccfcccfccc,0xaafaaafaaafaaafa,0xffffffff00f000f0,0xf0f00000,0xffffffff00ff0000,0xffccffcccccccccc,0xcc00cccccccccc],[0xffffff00ffff0000,0xccccccccffccffcc,0xccffccffcccccccc,0xff000000ffff0000,0xccccffffcccccccc]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x2e2e2e2e2e2e2e2e
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4,8,32]
def s0_QM:List Nat:=[1,16,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in2 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [3]
set_option maxHeartbeats 0 in
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x87a287a287a287a2
def s2_R:List Nat:=[0,1,2,3]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xaa00aa00aa00aa00,3,[1,2],true):=mkSlice (w:=9) s2_B s1_B s1_L (by decide+kernel)
theorem s2_s_1:SliceProp true s2_R s2_T (0xcc00cc00cc00cc00,3,[0,2],true):=mkSlice (w:=10) s2_B s1_B s1_L (by decide+kernel)
theorem s2_s_2:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,3,2],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
theorem s2_s_3:SliceProp true s2_R s2_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xaa00aa00aa00aa00,3,[1,2],true),(0xcc00cc00cc00cc00,3,[0,2],true),(0x3333333333333333,3,[0,3,2],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s2_s_0
 · exact s2_s_1
 · exact s2_s_2
 · exact s2_s_3
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,32,0x80,0x100,0x200,0x400,0x8000]
def s2_QM:List Nat:=[1,4,8,16,64,0x800,0x1000,0x2000,0x4000]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (65538,5)) else (65544,4)) else (bif bt v 3 then (65540,4) else (65539,4))) else (bif bt v 2 then (65537,3) else (2,3))) else (bif bt v 1 then (1,2) else (0,2)))
def s2s:=Packed.states g_in4 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 2 [0x16a01f1a134be25]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 7 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
def s2_x_3:=toC256 s2_d_3
set_option maxHeartbeats 0 in
theorem s2_n_3:2=s2_d_3.length:=rfl
def s2_d_4:=s2s 10 [0x4c31fb42f287d3045d3048cc9c03e250058b49a4016be172691f]
set_option maxHeartbeats 0 in
theorem s2_l_4:LevelN true s2_T 4 s2_d_4:=levelStep_fast (nl:=2) (nx:=s2_x_3) (s2h 12 7 [0x1170fcb58c]) s2_cfg s2_l_3 s2_n_3 rfl (by decide+kernel)
def s2_x_4:=toC256 s2_d_4
set_option maxHeartbeats 0 in
theorem s2_n_4:10=s2_d_4.length:=rfl
def s2_d_5:=s2s 9 [0x57c7e90f86e8f821f2331f0c3e407400e801f]
set_option maxHeartbeats 0 in
theorem s2_l_5:LevelN true s2_T 5 s2_d_5:=levelStep_fast (nl:=10) (nx:=s2_x_4) (s2h 62 7 [0xe2610791482d91482e432468c06cb0f13c2508360]) s2_cfg s2_l_4 s2_n_4 rfl (by decide+kernel)
def s2_x_5:=toC256 s2_d_5
set_option maxHeartbeats 0 in
theorem s2_n_5:9=s2_d_5.length:=rfl
def s2_d_6:=s2s 1 [15]
set_option maxHeartbeats 0 in
theorem s2_l_6:LevelN true s2_T 6 s2_d_6:=levelStep_fast (nl:=9) (nx:=s2_x_5) (s2h 9 7 [0x572b947]) s2_cfg s2_l_5 s2_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 7 := lowSearch s2_B s2_l_6 (by decide +kernel)

def s3_T:Nat:=0x6a6a6a6a6a6a6a6a
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s3_B s1_B s1_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,8,32,64]
def s3_QM:List Nat:=[1,4,16,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x1e1e1e1e1e1e1e1e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s4_B s1_B s1_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,16]
def s4_QM:List Nat:=[1,32,64,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,16,32]
def s5_QM:List Nat:=[1,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 0x1249 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x1efa1efa1efa1efa
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s6_B s5_B s5_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s6_QM:List Nat:=[1,4,0x100,0x2000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (1,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 2 6 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T:Nat:=0xa9a8a9a8a9a8a9a8
def s7_R:List Nat:=[0,1,2,3]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s7_B s4_B s4_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,32,0x80,0x100,0x800,0x2000,0x8000]
def s7_QM:List Nat:=[1,2,4,16,64,0x200,0x400,0x1000,0x4000]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in4 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_4:=s7s 1 [15]
set_option maxHeartbeats 0 in
theorem s7_l_4:LevelN true s7_T 4 s7_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T:Nat:=0xacacacacacacacac
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,0x80]
def s8_QM:List Nat:=[1,2,16,64]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 0x1111 0xffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_2:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_2:LevelN true s8_T 2 s8_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T:Nat:=0x88b088b088b088b0
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s9_B s8_B s8_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[16,32,0x80,0x800,0x8000]
def s9_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 2 [0x468d801e]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 5 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
def s9_x_3:=toC256 s9_d_3
set_option maxHeartbeats 0 in
theorem s9_n_3:2=s9_d_3.length:=rfl
def s9_d_4:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nl:=2) (nx:=s9_x_3) (s9h 3 5 [22]) s9_cfg s9_l_3 s9_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T:Nat:=0x2e002e002e002e
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
def s10_Z:List SliceD:=[]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=fun _ h=>by cases h
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,32]
def s10_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0xa8aca8aca8aca8ac
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 3 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x9898989898989898
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[8,16,0x80]
def s12_QM:List Nat:=[1,2,4,32,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 31 3 5 32 0x421 0x7fff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x2c2c2c2c2c2c2c2c
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s13_B s1_B s1_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[4,8,32]
def s13_QM:List Nat:=[1,2,16,64,0x80]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 0x421 0x7fff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in3 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [7]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x6e6e6e6e6e6e6e6e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s14_B s1_B s1_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,32,64]
def s14_QM:List Nat:=[1,16,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 0x1249 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0x888893d0888893d0
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xa000a000a000a00,3,[1,4],true):=mkSlice (w:=9) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xa0a0a0a0a0a0a0a,4,[1,4,3],false):=mkSlice (w:=1) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0000000f000,3,[0,1],true):=mkSlice (w:=12) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0xaa000000aa00,3,[1,2],true):=mkSlice (w:=9) s15_B s1_B s1_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f00,4,[1,4,0],true):=mkSlice (w:=8) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0xf0f00000f0f0,4,[3,0,1],true):=mkSlice (w:=4) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0xaaaa0000aaaa,4,[1,2,3],false):=mkSlice (w:=1) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0xff00ff00ff00ff,5,[1,0,2,4],false):=mkSlice (w:=0) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0x555500005555,3,[2,3,1],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false):=mkSlice (w:=1) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaa00aa00aa00aa00,4,[2,4,1],true):=mkSlice (w:=9) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0x333300003333,3,[3,2,0],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0x5555555555555555,4,[2,3,1,4],false):=mkSlice (w:=0) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xffff0000ffff,7,[2,0,1,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s15_B s8_B s8_L (by decide+kernel)
theorem s15_s_17:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,6,[4,2,1,0],true):=mkSlice (w:=8) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_18:SliceProp true s15_R s15_T (0x3333333333333333,4,[3,2,0,4],false):=mkSlice (w:=0) s15_B s10_B s10_L (by decide+kernel)
theorem s15_s_19:SliceProp true s15_R s15_T (0xf000f000f000f0,3,[4,0,1],true):=mkSlice (w:=4) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xa000a000a000a00,3,[1,4],true),(0xa0a0a0a0a0a0a0a,4,[1,4,3],false),(0xf0000000f000,3,[0,1],true),(0xaa000000aa00,3,[1,2],true),(0xf000f000f000f00,4,[1,4,0],true),(0xf0f00000f0f0,4,[3,0,1],true),(0xaaaa0000aaaa,4,[1,2,3],false),(0xff00ff00ff00ff,5,[1,0,2,4],false),(0x555500005555,3,[2,3,1],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,4,3],false),(0xaa00aa00aa00aa00,4,[2,4,1],true),(0x333300003333,3,[3,2,0],false),(0x5555555555555555,4,[2,3,1,4],false),(0xf000f000f000f000,4,[4,0,1],true),(0xcccccccccccccccc,4,[0,2,4,3],false),(0xffff0000ffff,7,[2,0,1,3],false),(0xcc00cc00cc00cc,3,[0,2,4],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0x3333333333333333,4,[3,2,0,4],false),(0xf000f000f000f0,3,[4,0,1],true)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
 · exact s15_s_7
 · exact s15_s_8
 · exact s15_s_9
 · exact s15_s_10
 · exact s15_s_11
 · exact s15_s_12
 · exact s15_s_13
 · exact s15_s_14
 · exact s15_s_15
 · exact s15_s_16
 · exact s15_s_17
 · exact s15_s_18
 · exact s15_s_19
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[(0,1,2)]),(15,[(0,0,1)]),(16,[]),(17,[]),(18,[]),(15,[(2,1,2)]),(15,[(2,0,2)]),(15,[(3,2,3)]),(15,[]),(15,[(0,2,3)]),(15,[(0,0,2)]),(15,[(0,1,2),(3,4,3)]),(15,[(2,0,2),(3,4,3)]),(15,[(0,0,1),(3,4,3)]),(15,[(0,0,1),(1,4,2)]),(19,[]),(7,[(0,0,1)])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[4,6,7,8,9,12,15,19,23,27,31],[0,1,2,3,5,10,11,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[16,64,0x80,0x100,0x200,0x1000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s15_QM:List Nat:=[1,2,4,8,32,0x400,0x800,0x2000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 32 32 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (35,7) else (33,7)) else (65540,6)) else (bif bt v 5 then (65538,6) else (23,6))) else (bif bt v 4 then (bif bt v 5 then (21,6) else (14,6)) else (bif bt v 5 then (11,6) else (9,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65541,5)) else (bif bt v 4 then (65539,5) else (22,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (20,5) else (17,5)) else (bif bt v 4 then (15,5) else (6,5))) else (bif bt v 3 then (65542,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (10,4) else (2,4)) else (1,3)) else (0,2)))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 9 [0xcdbb095931476236ebe4711b75d27bad88d93c8d4017846c013ba0f803e8076]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s15h 19 35 [0x1d4dd048b3ce89df276]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide+kernel)
def s15_x_5:=toC256 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:9=s15_d_5.length:=rfl
def s15_d_6:=s15s 40 [0x1b1789c8dc2047e2d63f1c40ba308174806e97d9102f3b1902f801c5d0038be300174384017c0402f06005efc00bcf86e01f15c03e2f848802b934802f80205e,0x5a8fc2c47e18637081ba5b7691ba618fdd9c7c3363e19b1f870822d8b08ed324761da3f2bd1fe61f8d98fdd947e98e3f1]
set_option maxHeartbeats 0 in
theorem s15_l_6:LevelN true s15_T 6 s15_d_6:=levelStep_fast (nl:=9) (nx:=s15_x_5) (s15h 228 35 [0xd8e12e9973430340a178d115a0fab92c6881239458d28c7d7c5e60ceaaf667f071a2f833b0d14c4354070106c3f423a997c20d0fd4e0b059c055d32aaafc4357,0x55d32a29c2a2d5a982b126999d0629c124d2c26a536a86f1865c5440208e653115b819303ae0621df1a09088dce13915ba]) s15_cfg s15_l_5 s15_n_5 rfl (by decide+kernel)
def s15_x_6:=toC256 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:40=s15_d_6.length:=rfl
def s15_d_7:=s15s 18 [0x57c7f487e387e307e107e1ba3f0e11f821f86a8ff10fe00fc8cc7e7aa3f0c3f643f203ffc3f003f]
set_option maxHeartbeats 0 in
theorem s15_l_7:LevelN true s15_T 7 s15_d_7:=levelStep_fast (nl:=40) (nx:=s15_x_6) (s15h 229 35 [0xe73e1196d8de25b0bce5829244df63786b1c45298c878ed96cb5e21492bfd4f175724328914767fd5f070f65891b0406220d9fd0b169615b3715c90c72451e35,0x2e1210c67761d4b17b70b4b51b9392c644300872e94217edc64ba44399e0a169ea392310e982b18489b8851496189b8082035886d86959982249102e1b7b2b15,0x2382f1]) s15_cfg s15_l_6 s15_n_6 rfl (by decide+kernel)
def s15_x_7:=toC256 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:18=s15_d_7.length:=rfl
def s15_d_8:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=18) (nx:=s15_x_7) (s15h 18 35 [0x20820ef64a4771def7b]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T:Nat:=0x9993d8d09993d8d0
def s16_R:List Nat:=[0,1,2,3,4]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,5,7),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xff00ff00ff00ff,7,[2,0,1,4],false):=mkSlice (w:=0) s16_B s2_B s2_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xff00ff00ff00ff,7,[2,0,1,4],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[4,6,7,11,12,14,15,16,17,20,23,24,27,28,31],[0,1,2,3,5,8,9,10,13,18,19,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[16,64,0x80,0x800,0x1000,0x4000,0x8000,0x10000,0x20000,0x100000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def s16_QM:List Nat:=[1,2,4,8,32,0x100,0x200,0x400,0x2000,0x40000,0x80000,0x200000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in5 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_7:=s16s 1 [31]
set_option maxHeartbeats 0 in
theorem s16_l_7:LevelN true s16_T 7 s16_d_7:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T:Nat:=0xac80ac80ac80ac8
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,3,2],false):=mkSlice (w:=1) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s0_B s0_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,3,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[8,64,0x80,0x200,0x800]
def s17_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0x341d2331e]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 5 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC256 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 3 5 [22]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T:Nat:=0xa8cca8cca8cca8cc
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
def s18_Z:List SliceD:=[]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=fun _ h=>by cases h
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,64,0x80,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,32,0x100,0x200,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 3 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x88b0d0f088b0d0f0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,12,13),(1,13,15),(2,0,4),(3,5,13),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false):=mkSlice (w:=1) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,5,[1,0,2,4],false):=mkSlice (w:=8) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0xcc00cc00cc00cc00,3,[0,2,4],false):=mkSlice (w:=10) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s19_B s8_B s8_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true):=mkSlice (w:=4) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xf000f000f000f000,3,[4,0,1],true):=mkSlice (w:=12) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xf0f00000f0f00000,3,[3,1,0],true):=mkSlice (w:=20) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,4,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xcc00cc00cc00cc00,3,[0,2,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,5,[3,4,1,0],true),(0xf000f000f000f000,3,[4,0,1],true),(0xf0f00000f0f00000,3,[3,1,0],true)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(2,[(0,0,1)]),(3,[(0,0,1)]),(6,[(2,1,3)]),(6,[(2,0,2)]),(3,[(2,2,3)]),(2,[(2,2,3)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[4,5,6,7,12,14,15,20,21,23,27,31],[0,1,2,3,8,9,10,11,13,16,17,18,19,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[16,32,64,0x80,0x1000,0x4000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def s19_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x800,0x2000,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 15 15 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (65539,8) else (65536,8)) else (29,7)) else (bif bt v 6 then (22,7) else (20,7))) else (bif bt v 5 then (bif bt v 6 then (16,7) else (12,7)) else (15,6))) else (bif bt v 4 then (bif bt v 5 then (14,6) else (13,6)) else (bif bt v 5 then (8,6) else (7,6)))) else (bif bt v 3 then (bif bt v 4 then (6,5) else (5,5)) else (65544,4))) else (bif bt v 2 then (bif bt v 3 then (65541,4) else (9,4)) else (bif bt v 3 then (2,4) else (1,4)))) else (bif bt v 1 then (bif bt v 2 then (65542,3) else (65537,3)) else (0,2)))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 20 [0xd0e492d81a1c657711d8211d2e3b78ded222a9ab455c43925361896199db476183b4b9e83549d8bd139dac5f8990e3a1eb862b1a5840d821e089a2c62fc037]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s19h 2 18 [0xbaf]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide+kernel)
def s19_x_4:=toC256 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:20=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 15 15 20 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=20) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 48 [0xb8fde0fcd102e82205d5840bc20817843c5e21e3fa83f003f1b51f80445d3400ba0021741002e800d52f62005e0100bc18017ab0fc2a47ef87e2123f2c3f283f,0x1608fcafc7e3e63fc500bcee63fcc3f0cb0bc203178306a97b1062f7a17fa1f86f44f11b0c4f0a51f89c8fccfc7e1023f6438ba3191771322f06645e3d71b9e]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 43 18 [0x12888ea1d931df7421abca99efa0d11cfa5e225eb8b8bc14a9]) (by decide+kernel)
def s19d5_1:=s19s 48 [0x21c7e1963fb437b43f0568ae1ae08ae33a3f943f60b09e69613ddd47e1f63f09b1fa0104f1611f8768f43b47e57a3d6188af4b115f10e2be2585e1188bc2763f,0x8fc4747c23a3f3411f30344f40689e58a3f0c51f8818fd80e2b9a1c5d0f31f8668fc2d47f48615cd0c2e9618fcd042e8888fe20fc1222e9a045d0438ba301174,0x94]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 45 29 [0x1e8e837fc3c3451e0294b5168cca9393cfddfcce9b9e8ce09fb6a1]) (by decide+kernel)
def s19d5_2:=s19s 9 [0xe48ed80e496c7247eeeec0b63ea3f2371fb0404f6148ae6863f]
set_option maxHeartbeats 0 in
theorem s19l5_2:s19L5 s19d5_2:=s19g5 (s19h 11 30 [0x3740257fde9778cc8ef]) (by decide+kernel)
def s19_d_5:=(s19d5_0++(s19d5_1++s19d5_2))
theorem s19_l_5:s19L5 s19_d_5:=(LA s19l5_0 (LA s19l5_1 s19l5_2))
def s19_x_5:=toC256 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:105=s19_d_5.length:=by decide+kernel
def s19_d_6:=s19s 19 [0xc07e807f487e887e687e387e307e107e087eb07e207e1aa3fc43f803f0c3f643f203ffc3f003f]
set_option maxHeartbeats 0 in
theorem s19_l_6:LevelN true s19_T 6 s19_d_6:=levelStep_fast (nl:=105) (nx:=s19_x_5) (s19h 299 18 [0x259869cd894c4230cd89b5a5728c96a52f6a13f22949a716c5106628de9fc8d68f68509dca8c49f4e66c4afa6621c62c712a245438ce06b9af3309e94b3d9aa0,0x96e75291c670c1d2f2be23d5ea1cdf0963894406fa2d0bbacb00e7d123f4b1c510199229667b315579b64ff0b757a5329d38b62510a348e4d8dd68a634e37c41,0x1fe0b68be99aa68cef68a929926995d933c8d8e8fa26f09f1a340c8947689ec2bc67d0305314b2c71298810894d9dbdfdcf]) s19_cfg s19_l_5 s19_n_5 rfl (by decide+kernel)
def s19_x_6:=toC256 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:19=s19_d_6.length:=rfl
def s19_d_7:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=19) (nx:=s19_x_6) (s19h 23 18 [0x2205086262626b3d9aa33]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T:Nat:=0x3cec3cec3cec3cec
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s20_B s5_B s5_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s20_B s1_B s1_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s20_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65539,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s20h 6 7 [0x1392]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0x2ac02ac02ac02ac0
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],false):=mkSlice (w:=1) s21_B s3_B s3_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[64,0x80,0x200,0x800,0x2000]
def s21_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T:Nat:=0xefa0efa0efa0efa
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s22_B s5_B s5_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s22_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0xaeef0c00aeef0c0
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x8800880088008800,3,[2,4],false):=mkSlice (w:=11) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xcc00cc00cc00cc00,4,[0,2,4],false):=mkSlice (w:=10) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s23_B s17_B s17_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false):=mkSlice (w:=4) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,6,[1,4,2,3],false):=mkSlice (w:=1) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s23_B s5_B s5_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x3030303030303030,4,[0,3,4],false):=mkSlice (w:=4) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s23_B s13_B s13_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0x8888888888888888,4,[2,4,3],false):=mkSlice (w:=3) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_10:SliceProp true s23_R s23_T (0x4444444444444444,3,[2,4,3],false):=mkSlice (w:=2) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_11:SliceProp true s23_R s23_T (0x2222222222222222,4,[4,2,3],false):=mkSlice (w:=1) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_12:SliceProp true s23_R s23_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_13:SliceProp true s23_R s23_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s23_B s1_B s1_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x8800880088008800,3,[2,4],false),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0x2020202020202020,3,[3,4],false),(0x5555555555555555,5,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[1,0,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,4,2,3],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x3030303030303030,4,[0,3,4],false),(0x3300330033003300,4,[0,2,4],false),(0x8888888888888888,4,[2,4,3],false),(0x4444444444444444,3,[2,4,3],false),(0x2222222222222222,4,[4,2,3],false),(0x3333333333333333,5,[0,2,3,4],false),(0x2200220022002200,3,[2,4],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
 · exact s23_s_9
 · exact s23_s_10
 · exact s23_s_11
 · exact s23_s_12
 · exact s23_s_13
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(3,[(2,0,2)]),(3,[(2,1,3)])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[6,7,12,13,14,15,17,18,19,21,22,23,25,27],[0,1,2,3,4,5,8,9,10,11,16,20,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[64,0x80,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000]
def s23_QM:List Nat:=[1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x10000,0x100000,0x1000000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 16 16 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65540,5)) else (bif bt v 4 then (65539,5) else (41,5))) else (bif bt v 3 then (bif bt v 4 then (36,5) else (19,5)) else (65544,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_4:=s23s 6 [0x145c84b6068a5590996557791f1ec8f24301074]
set_option maxHeartbeats 0 in
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s23h 1 19 [2]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide+kernel)
def s23_x_4:=toC256 s23_d_4
set_option maxHeartbeats 0 in
theorem s23_n_4:6=s23_d_4.length:=rfl
def s23_d_5:=s23s 25 [0x15c7247e9963f147c85e2c91fa0c85b6148af4b216c5147eefa3f77b1f9a18fe916397a4302ac8c85d9080ba2231798082f08c85e4020bd4841784342e48105c,0xb2c7e29318bcc23]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=6) (nx:=s23_x_4) (s23h 40 19 [0x2295ba0b9a9363636322b2454b4b18e09522d]) s23_cfg s23_l_4 s23_n_4 rfl (by decide+kernel)
def s23_x_5:=toC256 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5:25=s23_d_5.length:=rfl
def s23_d_6:=s23s 8 [0x8c3f603fc83f403fa43f683d903d103e]
set_option maxHeartbeats 0 in
theorem s23_l_6:LevelN true s23_T 6 s23_d_6:=levelStep_fast (nl:=25) (nx:=s23_x_5) (s23h 81 19 [0x1d12f8728ff54ffcc4e45a74dba73ff76b7290f8535d98ad846a66ed41819bcd14c4514851590985e188c2]) s23_cfg s23_l_5 s23_n_5 rfl (by decide+kernel)
def s23_x_6:=toC256 s23_d_6
set_option maxHeartbeats 0 in
theorem s23_n_6:8=s23_d_6.length:=rfl
def s23_d_7:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_7:LevelN true s23_T 7 s23_d_7:=levelStep_fast (nl:=8) (nx:=s23_x_6) (s23h 18 19 [0x10985e1ad76e1c2]) s23_cfg s23_l_6 s23_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T:Nat:=0x99b899b899b899b8
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s24_B s1_B s1_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0x3333333333333333,3,[2,3,0],false):=mkSlice (w:=0) s24_B s0_B s0_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s24_B s12_B s12_L (by decide+kernel)
theorem s24_s_3:SliceProp true s24_R s24_T (0xff00ff00ff00ff,3,[0,2,1],false):=mkSlice (w:=0) s24_B s8_B s8_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0x3333333333333333,3,[2,3,0],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
 · exact s24_s_3
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,16,32,0x80,0x100,0x800,0x1000,0x8000]
def s24_QM:List Nat:=[1,2,4,64,0x200,0x400,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (bif bt v 2 then (65537,3) else (1,3))) else (0,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_4:=s24s 3 [0x385c80ffe1f]
set_option maxHeartbeats 0 in
theorem s24_l_4:LevelN true s24_T 4 s24_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s24h 3 7 [0x123]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide+kernel)
def s24_x_4:=toC256 s24_d_4
set_option maxHeartbeats 0 in
theorem s24_n_4:3=s24_d_4.length:=rfl
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=3) (nx:=s24_x_4) (s24h 6 7 [0xa2e]) s24_cfg s24_l_4 s24_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x8fa08fa08fa08fa
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
def s25_Z:List SliceD:=[]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=fun _ h=>by cases h
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,16,32,64,0x80,0x800]
def s25_QM:List Nat:=[1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 3 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:Nat:=0x83838b8083838b80
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s26_B s13_B s13_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s26_B s1_B s1_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0xaa00aa00aa00aa,4,[1,2,4],false):=mkSlice (w:=1) s26_B s12_B s12_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false):=mkSlice (w:=0) s26_B s25_B s25_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0xffff0000ffff,5,[0,1,3,2],false):=mkSlice (w:=0) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,3,[3,4,1],false):=mkSlice (w:=1) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s26_B s24_B s24_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0xff000000ff00,3,[2,1,0],true):=mkSlice (w:=8) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_9:SliceProp true s26_R s26_T (0xff000000ff0000,4,[1,2,0],true):=mkSlice (w:=16) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_10:SliceProp true s26_R s26_T (0xaa000000aa0000,3,[1,2],true):=mkSlice (w:=17) s26_B s1_B s1_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xff000000ff000000,4,[1,2,0],true),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xaa000000aa000000,3,[1,2],true),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0xffff0000ffff,5,[0,1,3,2],false),(0xa0a0a0a0a0a0a0a,3,[3,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xff000000ff00,3,[2,1,0],true),(0xff000000ff0000,4,[1,2,0],true),(0xaa000000aa0000,3,[1,2],true)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,0,1)]),(7,[(1,0,1)]),(8,[]),(9,[]),(7,[]),(10,[]),(7,[(3,1,3)]),(7,[(2,0,1)]),(5,[(2,2,3)])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[7,8,9,11,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,10,12,13,14,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[0x80,0x100,0x200,0x800,0x8000,0x10000,0x20000,0x800000,0x1000000,0x2000000,0x80000000]
def s26_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 16 16 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65540,7) else (65539,7)) else (11,6)) else (10,5)) else (bif bt v 4 then (8,5) else (7,5))) else (bif bt v 3 then (65544,4) else (65537,4))) else (bif bt v 2 then (65542,3) else (1,3))) else (bif bt v 1 then (65541,2) else (0,2)))
def s26s:=Packed.states g_in5 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 5 [0x59e1ba70002962be1ba800e12cd007016d0e100296800099a58]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 19 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
def s26_x_3:=toC256 s26_d_3
set_option maxHeartbeats 0 in
theorem s26_n_3:5=s26_d_3.length:=rfl
def s26_d_4:=s26s 39 [0xdd3a0b6800dd3a070808c74241c200e81c20052cd83ee1c200d81c20057ce82da1c200e81c200374f01c20801e00160dd3c070804cf3c134800dd3c070802878,0xcd8a59387dc66c9c3362be5616d19b2b022cf298a68dd3147659a00ac00b3cac0052c57ccc2da0052ccc0037631d09000dd3a0014b0dd360fb800dd360015f0,0xb34214c72c6f1231589442b16786e94c52c57c374c61c259a5316d0e114b318cdc62b1219b2b]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=5) (nx:=s26_x_3) (s26h 18 19 [0x218a38944218e30ac23083]) s26_cfg s26_l_3 s26_n_3 rfl (by decide+kernel)
def s26_x_4:=toC256 s26_d_4
set_option maxHeartbeats 0 in
theorem s26_n_4:39=s26_d_4.length:=rfl
def s26_d_5:=s26s 42 [0x3365e0518ae48115c384116c0462b120056002964e1f7004e002be5616d00560010bc00374b800374bc1c200b81c200bc0801780162f004cf2f134802f00285e,0xc9042bc41f06ec62b920dd2b8a586e93c7dc3749e2be1ba5716d0dd2b840dd2d870c62b920e12b8708a593c7dc3849e1c22be5716d0e12b87086e96c66c7c1c2,0x59a372cf1b8a58af91c5b452c8e12315]
set_option maxHeartbeats 0 in
theorem s26_l_5:LevelN true s26_T 5 s26_d_5:=levelStep_fast (nl:=39) (nx:=s26_x_4) (s26h 181 19 [0x18a66ddd8f81fb676991bfc4aa79bfe1d324af02192a812578f2f56b8996ab5c43455155ae1e5697eeee2a9f686aeec27be39630ba37bc5637b45f3b9fb79c46,0x1fc09a5b491a1297449513d5985275f89e877829416d242898b29aba0c59c236e646970895274c9d296ab8145699b8515a1138b5534a45ea9a2c6298b]) s26_cfg s26_l_4 s26_n_4 rfl (by decide+kernel)
def s26_x_5:=toC256 s26_d_5
set_option maxHeartbeats 0 in
theorem s26_n_5:42=s26_d_5.length:=rfl
def s26_d_6:=s26s 11 [0x230dc90dc52c5e3ee2f15f1b8b68dc20fc3747e1c23f043f003e]
set_option maxHeartbeats 0 in
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nl:=42) (nx:=s26_x_5) (s26h 161 19 [0x654917c7374b78356e33a30a11f30aca7776d1c9d294ed0dc575457da39db61b8a6a6b76117a674af2d9fb0ee10e50846dc66d861926192121377611af0296ec,0x1749ee8bd354dbf2e1cd6c5a99a040c0deadaf747355550b975b48be39ba4d658be39bbfc6f4c]) s26_cfg s26_l_5 s26_n_5 rfl (by decide+kernel)
def s26_x_6:=toC256 s26_d_6
set_option maxHeartbeats 0 in
theorem s26_n_6:11=s26_d_6.length:=rfl
def s26_d_7:=s26s 1 [31]
set_option maxHeartbeats 0 in
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nl:=11) (nx:=s26_x_6) (s26h 22 19 [0x161864986486e1234eed2]) s26_cfg s26_l_6 s26_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T:Nat:=0x8880a8f08880a8f0
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xffff0000ffff,4,[0,2,1,3],false):=mkSlice (w:=0) s27_B s18_B s18_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s27_B s11_B s11_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xcccc0000cccc,3,[0,2,3],false):=mkSlice (w:=2) s27_B s8_B s8_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xffff0000ffff,4,[0,2,1,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xcccc0000cccc,3,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[4,5,6,7,11,13,15,23,27,31],[0,1,2,3,8,9,10,12,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[16,32,64,0x80,0x800,0x2000,0x8000,0x800000,0x8000000,0x80000000]
def s27_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 3 3 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (8,6)) else (10,5)) else (bif bt v 4 then (9,5) else (1,5))) else (65542,3)) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (65544,2) else (0,2)))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 10 [0x26ae426269e424a68e425082e4219ed8b49ac01305840160300c8680027254005a249]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 6 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
def s27_x_3:=toC256 s27_d_3
set_option maxHeartbeats 0 in
theorem s27_n_3:10=s27_d_3.length:=rfl
abbrev s27L4:=LevelN true s27_T 4
theorem s27g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s27_T 3 3 3 10 0x3fffff 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16 s27_t.perms s27_x_3 Wp hs=true):s27L4 Wp:=levelStep_fast (nl:=10) (nx:=s27_x_3) hs s27_cfg s27_l_3 s27_n_3 rfl h
def s27d4_0:=s27s 48 [0xd233c84b78517bc18bde046eefe374c71e86c84b1391b8828dc86426801e80c84d40009a00224b829e00b800354b98801700402e06005c01589a14e009a14e2f,0x4269a3e4268c28f720bde445e11b9096f1e2f16dc84b4d31ebc68f93447cf162f08b1dbc48ec377212de1c5e0b212c4847a4d62f1611da648ec3b47a23e3dcc3,0xf263e1511f0c2e]
set_option maxHeartbeats 0 in
theorem s27l4_0:s27L4 s27d4_0:=s27g4 (s27h 14 6 [0x10a367ddffd697ea]) (by decide+kernel)
def s27d4_1:=s27s 1 [0xbc3d]
set_option maxHeartbeats 0 in
theorem s27l4_1:s27L4 s27d4_1:=s27g4 (s27h 0 6 [0]) (by decide+kernel)
def s27_d_4:=(s27d4_0++s27d4_1)
theorem s27_l_4:s27L4 s27_d_4:=(LA s27l4_0 s27l4_1)
def s27_x_4:=toC256 s27_d_4
set_option maxHeartbeats 0 in
theorem s27_n_4:49=s27_d_4.length:=by decide+kernel
def s27_d_5:=s27s 28 [0x8c3f243fc82fc83f1f71fa0178af8fc2347e2da3fa43f683f183f0dd1f821f8448fc53c7e1aa3f0bb1f8b78ff10fe00fc8cc7e7aa3f0c3f643f203d003d003f]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=49) (nx:=s27_x_4) (s27h 65 6 [0xcb5ef520cc33cd0b46e08149d033043545184a3fca0245bc8622bc349c95501]) s27_cfg s27_l_4 s27_n_4 rfl (by decide+kernel)
def s27_x_5:=toC256 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:28=s27_d_5.length:=rfl
def s27_d_6:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=28) (nx:=s27_x_5) (s27h 21 6 [0x554703062aa2]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T:Nat:=0x2ee02ee02ee02ee
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s28_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T:Nat:=0xa32fa000a32fa
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,4,3],false):=mkSlice (w:=2) s29_B s10_B s10_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,4,3],false),(0x3333333333333333,4,[0,2,3,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,9,12,13,17,19],[0,2,8,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x1000,0x2000,0x20000,0x80000]
def s29_QM:List Nat:=[1,4,0x100,0x400,0x800,0x4000,0x8000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 2 2 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65544,2) else (65541,2)) else (65539,1))
def s29s:=Packed.states g_in5 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 2 [0x8cc7c7aa3e]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 5 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:2=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [31]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=2) (nx:=s29_x_4) (s29h 3 5 [0x67]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x2eeeee002eeeee
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,18,22),(3,17,25),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
def s30_Z:List SliceD:=[]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=fun _ h=>by cases h
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21],[0,4,8,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s30_QM:List Nat:=[1,16,0x100,0x1000,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 0 0 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 3 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T:Nat:=0x6aea6aea6aea6aea
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s3_B s3_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def s31_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T:Nat:=0x1ef01ef01ef01ef0
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s32_B s4_B s4_L (by decide+kernel)
def s32_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s32_QM:List Nat:=[1,2,4,8,0x100,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0x8780878087808780
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,4,[2,0,1],true):=mkSlice (w:=8) s33_B s3_B s3_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[2,0,1],true)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[7,8,9,10,15],[0,1,2,3,4,5,6,11,12,13,14])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[0x80,0x100,0x200,0x400,0x8000]
def s33_QM:List Nat:=[1,2,4,8,16,32,64,0x800,0x1000,0x2000,0x4000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0x8380838083808380
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s34_B s14_B s14_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[0x80,0x100,0x200,0x8000]
def s34_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0x2eee2eee2eee2eee
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s35_B s0_B s0_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000]
def s35_QM:List Nat:=[1,16,0x100,0x1000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def stop_T:Nat:=0x838b838093df3300
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,20,21),(1,8,10),(2,17,21),(3,0,8),(4,0,16),(5,7,39)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xa0000000a000,3,[1,5],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xf0000000,3,[0,1],true):=mkSlice (w:=28) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xaa00000000000000,3,[1,2],true):=mkSlice (w:=57) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xa000a000,3,[1,4],true):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xf0000000f000,4,[1,5,0],true):=mkSlice (w:=12) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xa0a00000a0a0,4,[1,5,3],false):=mkSlice (w:=5) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xaaaa000000000000,4,[3,2,1],true):=mkSlice (w:=49) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xff0000000000,4,[1,2,0],true):=mkSlice (w:=40) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000f000f000,6,[5,4,1,0],true):=mkSlice (w:=12) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[4,5,1],true):=mkSlice (w:=13) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x5555555555555555,6,[4,2,3,5,1],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xaaaa00000000,4,[1,2,3],false):=mkSlice (w:=33) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcccccccccccccccc,7,[0,2,4,5,3],false):=mkSlice (w:=2) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xaaaaaaaa,7,[4,2,1,3],false):=mkSlice (w:=1) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xff000000ff000000,6,[5,1,2,0],true):=mkSlice (w:=24) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[2,5,1,3],false):=mkSlice (w:=1) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xaa0000000000,3,[1,2],true):=mkSlice (w:=41) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xff00000000000000,4,[1,2,0],true):=mkSlice (w:=56) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x505050505050505,4,[4,3,5,1],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xff000000ff0000,5,[2,5,1,0],true):=mkSlice (w:=16) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0xaa00aa00,4,[1,2,4],true):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x2222222222222222,4,[3,4,5,2],false):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,2,4,3],false):=mkSlice (w:=33) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xaa000000aa00,4,[1,2,5],true):=mkSlice (w:=9) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xff00ff00000000,5,[0,1,4,2],false):=mkSlice (w:=32) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0x30303030,3,[3,4,0],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xc000c000c000c0,3,[0,4,5],false):=mkSlice (w:=6) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x22222222,3,[3,4,2],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,4,0,5],false):=mkSlice (w:=4) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xaa00aa00aa00aa00,5,[4,5,1,2],true):=mkSlice (w:=9) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xffff00000000,5,[0,1,2,3],false):=mkSlice (w:=32) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f0f0f0,7,[4,0,1,3],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x5050505,3,[4,3,1],false):=mkSlice (w:=0) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xaa000000,3,[1,2],true):=mkSlice (w:=25) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xa0a0a0a00000000,3,[4,3,1],false):=mkSlice (w:=33) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf000f000,4,[1,0,4],true):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xaaaa0000,4,[3,2,1],true):=mkSlice (w:=17) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff000000,4,[1,0,2],true):=mkSlice (w:=24) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xf0000000f0000000,4,[5,0,1],true):=mkSlice (w:=28) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xff000000ff00,5,[1,2,5,0],true):=mkSlice (w:=8) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xa0a0a0a0,4,[1,4,3],false):=mkSlice (w:=5) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xf0f00000,4,[3,0,1],true):=mkSlice (w:=20) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[0,1,4,2,5],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xf0f0f0f00000000,4,[4,0,3,1],false):=mkSlice (w:=32) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[3,5,2,0,1],true):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x33333333,4,[3,4,0,2],false):=mkSlice (w:=0) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],false):=mkSlice (w:=1) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[5,3,0,1],true):=mkSlice (w:=20) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0x3333333333333333,5,[3,4,0,5,2],false):=mkSlice (w:=0) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[1,0,4,5],false):=mkSlice (w:=4) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],false):=mkSlice (w:=6) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000,5,[3,0,2,1],true):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[0,4,2,5],false):=mkSlice (w:=2) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xffffffff00000000,8,[0,1,2,4,3],false):=mkSlice (w:=32) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[0,1,4,3,5],false):=mkSlice (w:=4) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff000000000000,3,[2,1,0],true):=mkSlice (w:=48) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0x50505050,3,[4,3,1],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x5050505050505050,4,[4,3,1,5],false):=mkSlice (w:=4) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xf0000000f00000,3,[5,0,1],true):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xaa00aa00000000,3,[1,4,2],false):=mkSlice (w:=33) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[1,4,5,2],false):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xa0a0a0a,3,[4,3,1],false):=mkSlice (w:=1) stop_B s0_B s0_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa0000000a000,3,[1,5],true),(0xf0000000,3,[0,1],true),(0xaa00000000000000,3,[1,2],true),(0xa000a000,3,[1,4],true),(0xf0000000f000,4,[1,5,0],true),(0xa0a00000a0a0,4,[1,5,3],false),(0xaaaa000000000000,4,[3,2,1],true),(0xff0000000000,4,[1,2,0],true),(0xf000f000f000f000,6,[5,4,1,0],true),(0xa000a000a000a000,4,[4,5,1],true),(0x5555555555555555,6,[4,2,3,5,1],false),(0xaaaa00000000,4,[1,2,3],false),(0xcccccccccccccccc,7,[0,2,4,5,3],false),(0xaaaaaaaa,7,[4,2,1,3],false),(0xff000000ff000000,6,[5,1,2,0],true),(0xaaaa0000aaaa,5,[2,5,1,3],false),(0xaa0000000000,3,[1,2],true),(0xff00000000000000,4,[1,2,0],true),(0x505050505050505,4,[4,3,5,1],false),(0xff000000ff0000,5,[2,5,1,0],true),(0xaa00aa00,4,[1,2,4],true),(0x2222222222222222,4,[3,4,5,2],false),(0xaaaaaaaa00000000,6,[1,2,4,3],false),(0xaa000000aa00,4,[1,2,5],true),(0xff00ff00000000,5,[0,1,4,2],false),(0x30303030,3,[3,4,0],false),(0xc000c000c000c0,3,[0,4,5],false),(0x22222222,3,[3,4,2],false),(0x3030303030303030,4,[3,4,0,5],false),(0xaa00aa00aa00aa00,5,[4,5,1,2],true),(0xffff00000000,5,[0,1,2,3],false),(0xf0f0f0f0,7,[4,0,1,3],false),(0x5050505,3,[4,3,1],false),(0xaa000000,3,[1,2],true),(0xa0a0a0a00000000,3,[4,3,1],false),(0xf000f000,4,[1,0,4],true),(0xaaaa0000,4,[3,2,1],true),(0xff000000,4,[1,0,2],true),(0xf0000000f0000000,4,[5,0,1],true),(0xff000000ff00,5,[1,2,5,0],true),(0xa0a0a0a0,4,[1,4,3],false),(0xf0f00000,4,[3,0,1],true),(0xff00ff00ff00ff,8,[0,1,4,2,5],false),(0xf0f0f0f00000000,4,[4,0,3,1],false),(0xffff0000ffff0000,8,[3,5,2,0,1],true),(0x33333333,4,[3,4,0,2],false),(0xaaaaaaaaaaaaaaaa,8,[2,1,4,5,3],false),(0xf0f00000f0f00000,5,[5,3,0,1],true),(0x3333333333333333,5,[3,4,0,5,2],false),(0xf000f000f000f0,5,[1,0,4,5],false),(0xc0c0c0c0c0c0c0c0,4,[0,4,5,3],false),(0xffff0000,5,[3,0,2,1],true),(0xcc00cc00cc00cc,4,[0,4,2,5],false),(0xffffffff00000000,8,[0,1,2,4,3],false),(0xf0f0f0f0f0f0f0f0,9,[0,1,4,3,5],false),(0xff000000000000,3,[2,1,0],true),(0x50505050,3,[4,3,1],false),(0x5050505050505050,4,[4,3,1,5],false),(0xf0000000f00000,3,[5,0,1],true),(0xaa00aa00000000,3,[1,4,2],false),(0xaa00aa00aa00aa,4,[1,4,5,2],false),(0xa0a0a0a,3,[4,3,1],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_60
 · exact stop_s_61
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(13,[(0,2,3)]),(35,[]),(36,[]),(37,[]),(38,[]),(13,[(3,2,3)]),(39,[]),(40,[]),(41,[]),(13,[(2,1,2)]),(42,[]),(43,[]),(44,[(0,3,4)]),(45,[]),(13,[(0,0,2)]),(12,[(0,0,1)]),(31,[(0,2,3)]),(46,[(0,0,1)]),(47,[]),(44,[]),(13,[(0,1,2)]),(48,[]),(44,[(0,2,4)]),(49,[]),(46,[(2,0,1)]),(31,[(2,0,2)]),(50,[]),(13,[(2,0,2)]),(31,[(3,2,3)]),(31,[(0,0,2)]),(31,[(0,1,2)]),(51,[]),(42,[(0,0,1)]),(52,[]),(53,[]),(54,[(0,0,1)]),(12,[(2,2,4)]),(44,[(2,2,4)]),(42,[(0,1,3)]),(44,[(2,3,4)]),(31,[(0,0,1)]),(44,[(0,2,3)]),(54,[(2,0,1)]),(31,[(2,1,2)]),(53,[(0,1,2)]),(42,[(3,1,3)]),(42,[(0,0,3)]),(12,[(1,2,4)]),(42,[(2,0,1)]),(24,[(0,0,1)]),(12,[(0,0,2)]),(54,[(0,1,2)]),(54,[(0,0,2)]),(55,[]),(13,[(0,0,1)]),(53,[(3,1,2)]),(42,[(0,0,2)]),(56,[]),(54,[(0,1,3)]),(12,[(0,1,3)]),(12,[(3,0,1)]),(42,[(0,1,2)]),(54,[(3,0,1)]),(12,[(0,1,2)]),(42,[(3,1,2)]),(57,[]),(53,[(2,3,4)]),(12,[(3,0,2)]),(58,[]),(12,[(0,2,4)]),(42,[(0,2,3)]),(42,[(0,3,4)]),(54,[(0,0,2),(0,0,1)]),(42,[(3,0,3)]),(44,[(0,3,4),(3,5,2)]),(54,[(3,1,3)]),(54,[(0,0,2),(3,5,1)]),(31,[(2,0,2),(3,4,3)]),(44,[(0,0,4)]),(54,[(3,1,2)]),(54,[(2,1,2)]),(44,[(0,2,3),(0,5,4)]),(54,[(2,0,1),(0,0,1)]),(54,[(1,1,2)]),(10,[(2,0,2)]),(54,[(0,0,1),(3,5,3)]),(54,[]),(54,[(3,0,2),(0,0,1)]),(42,[(3,0,1)]),(53,[(0,0,1)]),(13,[(2,0,2),(3,4,3)]),(54,[(3,1,3),(0,0,1)]),(59,[]),(54,[(3,0,2)]),(54,[(3,0,2),(3,5,1)]),(42,[(3,0,2)]),(12,[(1,0,3)]),(12,[(2,0,3)]),(53,[(1,3,4)]),(42,[(0,1,4)]),(54,[(0,1,3),(3,5,0)]),(54,[(1,1,2),(0,5,0)]),(54,[(3,1,3),(3,5,0)]),(42,[(3,0,1),(3,5,3)]),(12,[(2,2,3)]),(44,[(2,1,3)]),(54,[(1,0,1)]),(42,[(0,0,1),(0,5,3)]),(42,[(3,0,4)]),(54,[(0,0,3)]),(60,[]),(54,[(2,0,2)]),(42,[(0,0,4)]),(22,[(2,0,1)]),(54,[(0,0,1),(1,5,3)]),(42,[(3,0,3),(3,5,1)]),(12,[(1,2,3)]),(12,[(2,1,2)]),(54,[(3,0,3),(3,5,1)]),(54,[(0,1,3),(2,0,1)]),(12,[(3,0,3)]),(44,[(2,2,4),(3,5,3)]),(44,[(2,3,4),(3,5,2)]),(54,[(0,0,1),(1,1,2)]),(10,[(1,0,2)]),(54,[(0,0,1),(1,5,2)]),(44,[(1,1,3)]),(54,[(1,0,2)]),(42,[(0,0,1),(3,5,3)]),(54,[(0,2,3)]),(13,[(0,1,2),(3,4,3)]),(44,[(0,3,4),(0,0,4)]),(12,[(1,0,3),(0,5,1)]),(42,[(0,2,4)]),(12,[(2,0,2)]),(44,[(0,2,4),(3,5,3)]),(42,[(1,0,1)]),(12,[(1,0,2)]),(54,[(3,0,3)]),(44,[(2,2,4),(0,2,4)]),(22,[(1,0,1)]),(44,[(2,3,4),(0,3,4)]),(19,[(2,1,3)]),(12,[(0,0,3)]),(42,[(0,0,1),(0,0,2)]),(42,[(0,3,4),(3,5,2)]),(54,[(0,0,1),(0,1,3)]),(42,[(3,1,4)]),(31,[(2,0,1)]),(53,[(3,1,2),(3,5,0)]),(42,[(0,3,4),(3,5,1)]),(12,[(2,0,1)]),(12,[(2,0,4)]),(54,[(0,0,2),(1,5,4)]),(44,[(2,2,4),(0,2,3)]),(54,[(0,0,2),(1,5,1)]),(44,[(0,3,4),(1,1,3)]),(54,[(2,1,2),(3,5,0)]),(12,[(0,0,2),(1,5,3)]),(54,[(3,2,3)]),(54,[(2,0,1),(3,0,1)]),(54,[(2,1,2),(2,0,1)]),(12,[(1,2,3),(0,5,1)]),(12,[(2,1,3)]),(53,[(2,3,4),(0,0,1)]),(12,[(1,3,4)]),(54,[(1,0,2),(0,5,1)]),(42,[(0,0,1),(3,5,2)]),(42,[(0,0,2),(0,5,3)]),(12,[(0,2,3)]),(44,[(0,3,4),(0,2,3)]),(42,[(3,0,2),(3,5,1)]),(42,[(0,0,2),(3,5,4)]),(54,[(2,1,2),(3,5,3)]),(53,[(0,0,1),(1,3,4)]),(44,[(0,2,3),(2,5,4)]),(13,[(0,0,1),(3,4,3)]),(12,[(0,1,3),(3,5,2)]),(19,[(2,0,2)]),(12,[(1,0,4)]),(42,[(3,0,4),(3,5,1)]),(54,[(1,0,1),(0,0,1)]),(42,[(0,0,2),(1,5,4)]),(44,[(0,2,3),(3,5,4)]),(54,[(3,0,2),(1,5,1)]),(42,[(3,1,3),(3,5,0)]),(44,[(0,2,4),(0,0,4)]),(42,[(3,0,2),(0,0,1)]),(54,[(0,0,1),(1,0,1),(3,5,6)]),(31,[(0,0,1),(3,4,3)]),(42,[(3,1,3),(0,0,3)]),(42,[(0,1,2),(3,5,3)]),(54,[(0,1,2),(1,1,2),(3,5,6)]),(42,[(0,0,3),(3,5,2)]),(54,[(3,0,3),(1,5,1)]),(42,[(0,0,1),(0,0,3)]),(12,[(0,0,2),(1,5,3),(3,4,2)]),(54,[(0,0,1),(0,0,2),(1,6,4)]),(12,[(2,2,4),(0,0,2)]),(53,[(0,0,1),(0,5,2)]),(54,[(2,0,1),(1,5,2)]),(42,[(3,1,4),(3,5,0)]),(54,[(3,0,3),(3,5,2)]),(42,[(0,0,3),(3,5,1)]),(42,[(3,0,2),(3,5,3)]),(31,[(0,0,1),(1,4,2)]),(12,[(0,0,1),(0,0,2)]),(54,[(3,1,2),(3,5,3)]),(53,[(3,2,4)]),(42,[(0,1,2),(0,5,3)]),(42,[(3,0,3),(0,0,1)]),(12,[(2,3,4)]),(44,[(0,0,4),(1,1,3)]),(61,[]),(44,[(2,2,4),(3,5,0)]),(31,[(0,1,2),(3,4,0)]),(53,[(1,2,3)]),(13,[(0,0,1),(1,4,2)]),(42,[(0,0,1),(0,5,2)]),(12,[(3,0,3),(3,5,2)]),(42,[(3,0,3),(3,5,2)]),(44,[(2,3,4),(0,0,4)]),(31,[(0,0,1),(3,4,2)]),(42,[(3,0,3),(1,5,1)]),(54,[(1,1,2),(2,5,0)]),(31,[(2,1,2),(3,4,0)]),(42,[(3,0,4),(3,5,2)]),(44,[(2,3,4),(3,5,0)]),(42,[(0,0,2),(3,5,1)]),(13,[(2,0,1)]),(44,[(0,2,3),(0,0,4)]),(54,[(3,0,3),(1,5,2)]),(53,[(1,1,2)]),(12,[(1,2,3),(0,5,0)]),(44,[(2,1,3),(0,0,4)]),(42,[(0,0,2),(3,5,3)]),(42,[(0,0,3),(0,0,2)]),(54,[(1,0,2),(2,5,1)]),(42,[(3,1,4),(1,5,0)]),(44,[(2,2,4),(0,0,4)]),(42,[(0,0,3),(3,0,2)]),(54,[(2,1,2),(3,1,2)]),(12,[(0,0,2),(3,5,3)]),(42,[(3,0,3),(0,0,2)]),(42,[(0,2,3),(0,3,4)]),(42,[(3,0,4),(0,0,2)]),(42,[(3,0,1),(3,5,3),(0,0,2)]),(42,[(3,1,2),(0,0,1)]),(12,[(2,0,4),(0,0,1)]),(12,[(3,0,2),(3,5,1)]),(42,[(0,0,2),(0,0,4)]),(12,[(3,0,2),(0,0,1)]),(31,[(0,1,2),(3,4,3)]),(12,[(2,2,3),(2,2,4)]),(42,[(0,1,2),(3,5,0)]),(42,[(3,0,1),(3,5,2)]),(12,[(1,2,3),(2,5,0)]),(42,[(0,1,4),(3,5,2)]),(42,[(3,0,3),(3,5,1),(0,0,2)]),(53,[(2,1,2)]),(53,[(3,1,2),(0,0,1)]),(12,[(0,0,1),(2,2,4)]),(53,[(0,0,1),(3,5,2)]),(44,[(0,2,3),(1,5,4)]),(44,[(3,3,1),(0,4,0),(1,5,6)]),(44,[(0,2,4),(1,1,3)]),(44,[(2,2,4),(1,1,3)]),(49,[(0,0,1)]),(42,[(3,0,1),(0,0,2)]),(12,[(1,3,4),(2,5,0)]),(53,[(2,3,4),(0,1,2)]),(13,[(0,0,1),(3,4,2)]),(53,[(2,3,4),(3,1,2)]),(12,[(0,0,1),(1,5,4)]),(54,[(0,1,2),(1,1,2)]),(54,[(0,0,1),(3,0,2),(1,6,5)]),(42,[(0,0,1),(0,1,2)]),(53,[(1,3,4),(3,1,2)]),(53,[(0,0,1),(0,1,2)]),(12,[(3,4,2),(1,2,3),(0,0,6)]),(53,[(1,3,4),(0,1,2)]),(42,[(0,0,3),(3,0,1)]),(53,[(1,1,2),(0,5,0)]),(12,[(2,0,2),(2,2,4)]),(44,[(0,3,4),(1,3,1),(0,4,0)]),(12,[(3,4,2),(1,2,3),(0,1,6)]),(44,[(1,3,1),(3,4,2),(3,6,3)]),(12,[(0,1,2),(2,2,4)]),(12,[(0,1,3),(1,5,4)]),(53,[(0,0,1),(1,1,2)]),(42,[(3,1,2),(3,5,0)]),(42,[(0,0,1),(3,5,4)]),(44,[(0,2,3),(3,5,0)]),(13,[(0,1,2),(3,4,0)]),(12,[(3,0,3),(1,5,4)]),(53,[(3,2,3)]),(53,[(3,1,2),(3,5,0),(3,4,3)]),(12,[(2,2,4),(1,2,3)]),(12,[(1,0,2),(0,5,1)]),(53,[(3,1,2),(3,5,0),(1,4,3)]),(42,[(0,0,1),(0,5,4)]),(12,[(2,1,2),(1,5,4)]),(12,[(0,0,1),(0,0,2),(3,6,3)]),(12,[(1,2,3),(2,5,4)]),(12,[(2,1,2),(2,2,4)]),(42,[(0,0,1),(0,1,4)]),(12,[(2,0,2),(1,5,4)]),(12,[(0,0,1),(0,0,2),(3,4,2)]),(54,[(0,0,1),(3,5,3),(3,0,2)]),(42,[(3,1,4),(0,0,1)]),(42,[(0,1,4),(3,5,0)]),(12,[(0,0,1),(1,0,4)]),(44,[(0,4,0),(0,3,2),(1,6,5)]),(42,[(2,0,1),(0,0,4)]),(12,[(0,0,1),(3,5,4)]),(53,[(0,1,2),(1,1,2)]),(53,[(0,1,2),(1,1,2),(3,5,6)]),(53,[(2,1,2),(0,0,1)]),(53,[(2,1,2),(3,1,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[8,9,12,13,16,17,18,19,20,22,23,24,25,28,31,39,40,41,47,48,49,51,55,56,57,63],[0,1,2,3,4,5,6,7,10,11,14,15,21,26,27,29,30,32,33,34,35,36,37,38,42,43,44,45,46,50,52,53,54,58,59,60,61,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x10000000,0x80000000,0x8000000000,0x10000000000,0x20000000000,0x800000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x400,0x800,0x4000,0x8000,0x200000,0x4000000,0x8000000,0x20000000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 354 354 0x3fffffffff 26 38 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (67,11) else (39,11)) else (76,10)) else (bif bt v 9 then (75,10) else (73,10))) else (bif bt v 8 then (bif bt v 9 then (72,10) else (68,10)) else (bif bt v 9 then (63,10) else (58,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (54,10) else (52,10)) else (bif bt v 9 then (47,10) else (45,10))) else (bif bt v 8 then (bif bt v 9 then (26,10) else (20,10)) else (bif bt v 9 then (7,10) else (4,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (87,9) else (74,9)) else (bif bt v 8 then (71,9) else (70,9))) else (bif bt v 7 then (bif bt v 8 then (64,9) else (62,9)) else (bif bt v 8 then (61,9) else (60,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (57,9) else (55,9)) else (bif bt v 8 then (53,9) else (51,9))) else (bif bt v 7 then (bif bt v 8 then (50,9) else (43,9)) else (bif bt v 8 then (42,9) else (40,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (38,9) else (23,9)) else (bif bt v 8 then (19,9) else (12,9))) else (bif bt v 7 then (bif bt v 8 then (10,9) else (8,9)) else (59,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (49,8) else (48,8)) else (bif bt v 7 then (37,8) else (35,8))) else (bif bt v 6 then (bif bt v 7 then (34,8) else (33,8)) else (bif bt v 7 then (30,8) else (29,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (28,8) else (14,8)) else (bif bt v 7 then (9,8) else (6,8))) else (bif bt v 6 then (bif bt v 7 then (5,8) else (3,8)) else (65540,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (31,7) else (27,7)) else (bif bt v 6 then (25,7) else (24,7))) else (bif bt v 5 then (bif bt v 6 then (22,7) else (17,7)) else (65544,6))) else (bif bt v 4 then (bif bt v 5 then (65542,6) else (65541,6)) else (bif bt v 5 then (65538,6) else (21,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (16,6) else (15,6)) else (bif bt v 5 then (13,6) else (11,6))) else (bif bt v 4 then (65539,5) else (65537,5))) else (bif bt v 3 then (65543,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 354 354 0 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms [] Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=0) (nx:=[]) hs stop_cfg (LevelN_nil true stop_T 4) rfl rfl h
def stopd5_0:=stops 48 [0xc731c00d8f21003436418c006c29063022628c6300044c520c60036318c0800d906001a2d8e63001b18e1ea01b1cc14a01b1cc6001ee8a4184166c730828d8e6,0x36837c47226f44837c47226d4607e437c4724633361cd3d04666c7208ccd8e61019b11ca442033608911864d8c678d8734f27821b1c4f2a3d9e4d71471875806,0x5710a3c30e2a771124df3c2466d3cea6e94ef369b6539c0ab487188e4d8e611c9364e630d88e4c73048644418c120c388831804d8c70df10f324de8906f88797,0xf1698a38cb4e60a398d25312e7bd0a9dc408f0db8508a9dc508f7ab8246851e187f]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 24 357 [0x6bd677fbfeb340740207efa0ef9eb35df]) (by decide+kernel)
def stopd5_1:=stops 22 [0x9ca72d92d723de95211ef4690a70ab2d729c9c42aca718b1fb1b938d384554a74e14853bd0a42b862c624554e60ab34b4871bcfa42b82acb55218e39e15690c7,0x873df2ad395ebca734d34f29cd35eb4a727123b29d38deaca77a92d729c9c5e]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 0 357 [0]) (by decide+kernel)
def stop_d_5:=(stopd5_0++stopd5_1)
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 stopl5_1)
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:70=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 354 354 70 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=70) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 48 [0xf016f80364b71fdc05b804e72dce00c079601192d845c0603db0742d831ce003c831fa16c1b328be115945f1e0040525550364bea822a5f54ac58fa091a858fa,0x1261d1285f082810525448414089511ee02dca27396e9d22c780e7298034cf5273c05b863e008799a8962eca160d33e76142c79d02858f323d2c5d96d962ec7f,0x9c060b72c7d13a862c7d6c0c00b265403002c990fe862c7d002c7c27d061132c7d087c58524c9d658be23d7b12dca362dc613996e37650be105070a49890c105,0x3002c1a6]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 14 357 [0xa96db6a77cdfdf0c12]) (by decide+kernel)
def stopd6_1:=stops 48 [0x210592a3058214de0ef2da0de0830c58f37b71bded4b17cf663b880b72c77180058521c609002c87061ff2c7d002c5ba7d060d92c7d06005855d380c22a58fa,0xf0a49845c03e14933ee828f6304ee00ce3012200520c602446004583642c4be2cd8b719f2c5d900962f86ecb17c20b0e1493121820b24c3a258be0420b0a4a89,0xdf1c57bdd96f95e5bef72579e00f852461d601f0a498e007c29322793801f264232f851ec2001ee8a498c007c29063001f0a458c007cd11600f8344524c1ea01,0x3a67001e43a7d0b61000713da4c9da2001dc6a7d0be2]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 25 358 [0x150be9ef8aeff7c1335873be54a9e03dfa943]) (by decide+kernel)
def stopd6_2:=stops 48 [0xe1ce00ee1170016e773e2802fba3e197dd13bcbee8f825f3dff42f9ef7a17c1cfd0be0b7e85f004ef2f8b8fa17c5c358554ee2411820024c47e7001e447fd0b6,0x80363d86060b73d8016e843e8306c843e8308a843e8305b843e8f00f475279802f80121fa3d829400e1493121814a01264f1005f0db8600112a2030c00225422,0x8520e6090c00838080d8f61816f00f60f50e7007707a800b73b83d400e149312181ea01267cb005f060d927d3e8365f24be0c22a7ca7d3e3802f8305b9f19f41,0x1a238524c486000d14984006c738c1016e7398003]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 18 360 [0x132d4a09b7c1328265fb39df04cbdf0]) (by decide+kernel)
def stopd6_3:=stops 48 [0x8002266f182430020c60005e99c600041487182400221c601001487182408021c604001c2946304860800a306f883e7368c07e8014831827f006f180fd180116,0x378c07380378c00093378c05680370c05680378c08380370c00145338c6c006b18a000d6300070a418c001c2916301e600ce3048034418c48002906302264f1,0xe1001b0a4984000b76893081131473080022629261001b1cc304003554986080016e930801a070a51890c1003428c637001487180e300290e301ce00521c6370,0xeb0038524c7000e149913c9c003932241d630024ce80363d891c1801320e71192f84642dcb]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 103 364 [0x54d9394d4d91b4f130c8935f7c132f7cef8bb3eff7d766953e9e083869f7cb516e74f13be77d02629942aa51508aab30ef857be8132a18c1108dc20644f195df,0x3be098a7df04cbdf04dbe6449453359268d34209a27df]) (by decide+kernel)
def stopd6_4:=stops 48 [0x89f65d1c4fb007d1c4f9007c1c4f7007c1c00f9a7d1c0040e791729c0079003e92053e13d4017c702b401f07041c01f0736003ca81c00790419c00796a3800f2,0x1dc1d6002dcee381ce00fa380034cf8397801f070005b9f4713d401f47141cba380141cfa3801414f25033800f23800facf85013800f84ff3800ea4fd3800ea3,0x78a3ad434017c27a0024cde13d0f1006f5050b00731e003852473000e14930a3801c292600d941ce01b2849ec01b0e69ec8003639c61f696e01b383d83ac39c0,0xfc4364be3c00a0452467828400a4a8f13e8a3acf1f]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 50 360 [0xef8805d3211af335aa9ac3be2217f3df110bf9ef85fcf7cb292f7c48bd968cef94677c0338c]) (by decide+kernel)
def stopd6_5:=stops 48 [0xf23cfb25d8eaa8897c3aafae5f1e2050229233c7e628eb3ca1e28eb304861041df546f7d31dcf26b97634214200fa27d2452ec684fbcbb0d97d12f8365f3cbe,0x875901940875b26c39a7b0864d8e630c870a418c1218c9061256c53bc1d72e9e362cc6f5e603cc6f5e4a3e9e609479063bc94793c103852444863c10913c118,0x3e8c0fc880c8d180c10a111a1710da0da0c10b9cfa0c4863b279852b629c6dc34408951018688112a9810210fa515085dd8101027d0dd84097ca26fb65f0db94,0x486080c11621d10c10fa2418620304588fd4304]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 79 373 [0x55e73404e24334ed2233ed0a60278e092619f26b0477c94c133da4450f5913be90a6503013b5994b399673120d6aa6b22e4ef8a7df3b66adc132a]) (by decide+kernel)
def stopd6_6:=stops 48 [0x8618948773f1a42bd23f095e5a63f865192f8fe47f0cd88e4f30cd8734f66cfbe5b860973573d825df74b75170c5f10086087d1fb86087d080cd8e61bb0c10fa,0x4b9ab9ec12efd25b8880d8e60f56c53e66c5a8ccc6b27ae66c5b8c3592dc4661c2924119870a49890c1199242430466499f9c6f1198ba4524cfca3b855864873,0x305d628c70d16c53a451b2bd4746f51d4857a8d8defea3785f89595cfe637bf88de1570121ce3130121dc91fbcaf7ed4857c06c39a7b367eb2de00]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 52 378 [0xa71d92724b346b35811eb35826214c931139405334299453013a998a6529e6535826cf43988ae6175a17a]) (by decide+kernel)
def stopd6_7:=stops 48 [0x83980568520e6010414859824082216607e44050a346037c4091a346043631c7e440509f41be2048cfa0df11709bd120df11709b51a1f90df11711a0df11c8da,0x9711a1b18e60824519c61b0a31cc3621cc04b92e6090c0883982418611073110519c60944338c0c886f188810521c609440887180c3886f180438520e6090c04,0xc472738ddc42f890c1111261d1885f120c31111263f5885f0210d8e71052d0a49845c6c7308e438524c48608e49308e45da292624239123a4c14621b1cda025c,0x55851a439c82db14e12eff25b900c42f8fde217cfee3b886]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 139 382 [0x27243399ccd0522e44aa42a644c1926e41314d137237cea026d332903304ca3fcc132a20e51bfecc405b30e2127911072bf66238c24c120a4988114930a59c62,0xe4c9347a49c934d13479aa63b0409896cf7c132f7fbe09f7ca1c43b122b988ec4d2904ae42d9824ae49c90aa9421a6ec1e4c]) (by decide+kernel)
def stopd6_8:=stops 48 [0x500637c008ee10670634f33890ab7ff4857a47fd2bdd055a439c9e4e05a9e41d6d8a738d8b3ec30d6cf5ecd8b5186b65bf66c5b9c0972cc25dfecb70833810f3,0x984f0b9b629f9362dc61af96e9ba37a6d8dfc891c34cf524735f2df926c96f00e3b855a470739c2092e8e1ae974a427221f47147e21f500a3d9c12b2e8e17797,0xf050fab8851e0a1153b8891e0a1b82468d1e1870a1b88d26f9e0a13682aee2439d240795f01a90af3d7070a40e65c1c29066d0165b84bc0496e78a0c9b283]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 91 370 [0xc063f060c66a883063b031b8100319833580a31e65fc89fa31e65fcc5cc8b985fc845ccbf9100c46062f03158187d539ea73f383138d62e0c4e1da02a02ae7e7,0x12064754063f031d8396e03238018dc0c862d]) (by decide+kernel)
def stopd6_9:=stops 48 [0xcf142823aca1414c3b814c08292a19f08a0eb6d28b71cb945d8de92497c7f780b7c04925b06392496c1cb80b1e61af80b1e618e5ad1e67876ee1a6143703dcda,0x34bb3c0870a48c14c1c29263c1e608eb0f30530ee04d941ce09b11c9e63053541ce78105e9d60a605e9dd60534bb3c0ad0a48c14cb429263c10f68eb5230872b,0x1de104ba929af02e12e5b84bc0a96f02612e5b9e0bd0f73acf06d85e9d73048c21f53028420a4a8f05e843ae605e843b8f143843ae6143843b8f0cf823ae0445,0x2f18192dc25c23ca75291dc25d4a4b7527]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 31 357 [0x57caf84649ac3f650919350849084935eb0b6da8714872dc]) (by decide+kernel)
def stopd6_10:=stops 48 [0x9db04a96e6c630b73491dc834d24b740d8734e78481b1c6d85dca7186c298d784d931ae5130861ae4883531af61b16e166d8ff4d76c2ea53c0ef82fa06cbc4b7,0x682520f2dcf07986d9d6a4e41e5b9e3f92ecfe6617c2f6d8a71796c53c11b62ddb11ca839db0e6a839e085b16f09b2831e1363fd35db1a496f03e11e53b608f2,0x819dc49615690e724b1894877055854a439c2a520aa9dc68b84554ee2d548478e7a423cf1699765a730be3c1b63852467828470a48e60508e14934c1a31c292,0x34b4855855a410339c6252]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 66 402 [0x2c1314c0b04c053045a4a76147590f29d851d6434f7c44e991a662069988398f0e63f5802623ba94f004f1e09971e8]) (by decide+kernel)
def stopd6_11:=stops 48 [0xe74033490e70ab2f74873855a42f539c9342ad21ce5e615690e712d3447673a00a423cffd211e15690314e71fb4818a75855865a439c2aca2d21ce51690554ee,0xad22049ce31291024ee82b4853855a03a439c2ad20aa9ce3162aa538c5a415539d01d20aa9dc80690a7403482aa73c14a415539e09d215e31290554ee4053490,0x3f690e7a4906e4eb0ab48372738c58dc94e316906e4e74054853a02a41b939e0c520dc9ce3f6906e4eb82f4857c16a42bc2ac62521ce316312538c58c4a439c2,0x5b215690e70ab4881673a452b2be0d5215e920ccaf0ab1fb48738c58fd94e316]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 40 407 [0x11ac04c1342e098262facd6511a6698a649ab2de68a499265eb3594d7aca2e5]) (by decide+kernel)
def stopd6_12:=stops 48 [0x434853c20a42be0fd215e5b309219e5b29102ccf83d4853855a409939e1055a439c2ae0ed21cf07215690e70ab48a5673c1b855a439d03c2ad21ce15691034e7,0xf27a11c4bc9e12d1dd23b39cd95312e4226ca4b89691daa39c9c44b4af2f9f108a7917cf82053e938c6f4834a5396b8de90b5caf2711bc9c5215e81e91034cf8,0xa34b74e51bc6fcd3d04ce734d1bf2bcd346f36328d2de16c254b78591dcbe44acba85712b2b84ad044be8551be14c778511be13c7784d12f27e12c4bc9f84912,0x85d1f94b4]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 58 414 [0xa099428061f93542004ca260643052a40cbac24ca0a689a1729ad1305356835816af594b0]) (by decide+kernel)
def stopd6_13:=stops 41 [0xb38a48c36c3dc51d67905c51d67a18c36ceb0a10f714759e0a115314919e12314759e18714759e8610a13ae60918a3b861e60a3b8fc660a3ba620a8a3ba17c5f,0x62461ee5d8d08919767bd0919d67854c48cf34193c246799e187f4759e1871533cd064f0c39e70ce379e53114719e1db0f714919e52f14759e8650f73acf06d9,0xf0888ed9c678a1c3dceb3c2223b6759ef8f61b67be5d8d086d8439d67821cd9ceb3c50a1b6758d0a0b976342143e8eb1a10a11533ccf7a15338cf0db8508a9a4,0x1e1db2870f748c]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 75 397 [0x8f4ad66fee24ac865cc8712fcc1aac035583895488293826ea36651a7ad66b328683281940f58ec11995adf6616921692169282d24155d6098c9ad6b]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++(stopd6_1++stopd6_2))++((stopd6_3++stopd6_4)++(stopd6_5++stopd6_6)))++((stopd6_7++(stopd6_8++stopd6_9))++((stopd6_10++stopd6_11)++(stopd6_12++stopd6_13))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 (LA stopl6_1 stopl6_2)) (LA (LA stopl6_3 stopl6_4) (LA stopl6_5 stopl6_6))) (LA (LA stopl6_7 (LA stopl6_8 stopl6_9)) (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 stopl6_13))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:665=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 354 354 665 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=665) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 48 [0xb843c03e3f843c0163faa00507f4ea800fe0cfa800fea80051fc4aa003f8014797c5f600bea802b1fc14f5001fc1235001fd500163e839c817e16e40bfa858bb,0xe002028a7f12080207f00204f67f007c40526c4ee0081fc00820d9fca660081fc1220080a4d8245800209b562c40fe0912c40fe006d25f08780ac77053887803,0xce0081fc8420081fc0107cbe24008284baf00207e000b7207f148802f89d40103f801015912e2130040fe0083a5f200040525c49000209709f80207f05680207,0x45481fc0080a50974e0040525c1]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 91 357 [0x2a13d427b02d659c033627a7b376a10374dda5bec93f66984606ce16b369b13e19f0d9cb6bbecb6867c377da0f2118843609818a66e59bcfdaad25e6a5a6cec9,0x5b3d]) (by decide+kernel)
def stopd7_1:=stops 48 [0x51fc0250a3f8900947f149802f88540103f87fc0103f801024f3f8f00207d06c902f8006c903f8754017c31e0081fc8460081fc3be0081fc13a0081f822a40be,0xf7018111eeb80603ddd00c07b00c0b0f6fc0301ed82b16ee831c01ec18e0161ec18ff801ec18e0071ee18ef8b70010210f92c1025d8094a0fe9c0251fc19e02,0x43ec29ca043eca3e147b947c10fb28f961fc1225021f650b0a3eca168c7d922858fb6050b1f650b223ed7142c7d942c38fb9050b1f650b2c3e8060507bce018,0x52b]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 174 359 [0x49bdda0fd61412154bd410d885367b145a19ed543ffdfb0ca6ed59f0f2da079f3768d437dfb652d6415b0670ea819cb073b76d0066edab6213ddb57f3a10acf3,0x3365acd01935c7d0192d2ab4d94d9af3ec32966ed2a569b37697d862bbe5569972eebe52f94dda8dc29ce165c3beb5db832e19b0a1cb94d95f4250]) (by decide+kernel)
def stopd7_2:=stops 48 [0x9fa502dcbf004e65f93a942ff600287bd00050f71fd285f91e802fca08997e00b6cbf427285d9c0050fa282325f008692f9094017c22e00a1fc53a17c014d4be,0xc72810fb0c7c05b94081087ce00812dca4a147f122928fe281251f452650be1ff285f940d92fc029c97e00a0ab9fa50454bf00a6e5f873942fc01a897e00a069,0xa60087994c0b0f6163c05bc3594c07ba7494c07b94c028f7245301ef20a603dca60087d94c0b0fe5c18e50f70c72810f30c728b0f60c72838f70]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 262 364 [0x2de0bbe3664cf82ed8b4a31542c243102b9d21a70171ddf0a067fcf9c402e1bbe06e7fcd0aa1b9b6700c45b9b005bf08de90d380b76af853d9bc428674ad0899,0x77db8750dda0bae05d309267b87bf0ccb523dc96667d26669fbcbcf59e73ac17bc5a0bd6286667ccb928240ccb90b42f82f382f99f05e302e58cfda0b9e33e5f,0x9afd860bf63665c82fb8017fdacf39a9afd860bf63665c82fb8b7e660be62d358182f98d88630deb05f313d4372417cc8145b53d8213870486cf9981e7cddbec,0xd9b84ac802f9bd8704872e6bb715a6fdc146eed0780bfe3582fb8f39a]) (by decide+kernel)
def stopd7_3:=stops 48 [0x3eca2c1c7f145810fa425285f0829f0fe105051dc484143b84144c7f701050fe105071fc304143f8414087d0b1aa2bca0b1843ec6f4a043eca60447bae2980f7,0x285dec285bd0285b91e8fe47a50bf083285bea285b85c942eca0629765070a3dc4c4a1765b63f942db2fc90c287b9408b2eca04147d940918fb245021f6c0a04,0x53b0058fe3c50bb5391fca0ab97a13a50bd5371fcd44a17e28250bb281a65ede285e9398fe509ccbf86d285fd8]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 286 384 [0xcfdb6f29a6541eb37ed130af9419bb79b153f61819b12b7360829a26841c43649354d080e594185042a10e92a436430a161b00cde01e1b0cd8654c853be4a6ed,0xde87624730f9905cb7a2711249a4c96667ede8146b29f130984b3cf8237889487c48bd9b11bd1aea1b46e080d88292436699ac13aa18c365bd028262498944f3,0x82571a9aea200d11b289c88111aea20e5b8465b88108c37ef50e2944275fa6210c6060e2688679fb7d50c61b2724d028b7533a2753a819687cc81bd4571d826e,0x184e8b7889c8bf]) (by decide+kernel)
def stopd7_4:=stops 48 [0x9e589f7c5851ee09f163edf16587f087c58fe4292c5d857962f54f4b17612208b1f612218b1f42125961fc582c4be0a72fd2bcdadf16f58b0609fc12258304fe,0x2e00b1fc36a00b1f45ba17c010acbe1592c5f1b6962ec1562c7dd62ce0fe1158b1dc1ab163e8b44b17647e58b71d32c5b87f962f8d4cb17614e08b1f7e0b17c3,0x2c6f0042d2f83002ca13a9c180164e83002df13a0cf0c00b27418016149d06005a3274483002c9d300c00b27418016449d2e0c00b274180161c9d480c00b2742,0x24200164b8c00]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 235 357 [0xa759873511b0d04904dc51ed22d621030e09b88060c66f61db831991ed21db826b0ceb9116870ff9a8186749cb2197e557b062f1ac3cb7dc0f6911ec43f65f65,0x76b418dc2113e7f9ca701afd51b2124bf433a0f3e28f57766d237570e4b8618b26c05e0620f282fc485e1eea065a1e1ed285204020180a1100ea21b404f0373d,0x66b03398c49066f033580dea208c407fca0fde750356833385e0cc640cbe17ff618832d8195dec306530327bd865a0c9606470321818fc0c]) (by decide+kernel)
def stopd7_5:=stops 48 [0xcfd1152c5f873962fc0160d33f42dcb17e4ea58bfd800b1ef400163dc7f4b17e22658bf3800b1f423258be007d25f07d802c7d0ad802c7f0053f2f84002c292e,0x962f4316547dae0c58fb0c5871f6303163ed0d4b17c5faa8a57c37962f90ccb17ca866e257a1896587f1636f2f90c50bcb736b5412dc7fcb17e1b258bf005855,0xc2cb0fe045961f420b7c3f84161477121058ee105931fdc04163f84161c7f0c1058fe0420b1f420b68378c082c6f082c10a7f077882c7f182c4f8be]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 242 396 [0xce72d66060ca6279a5720ce6064f06060c96064714cccf83218ae667d060c7e04ae4a189548847181f39833e712177cd9b04081813887c869f040c19bc51119,0x72df623c571d86bdc067f01a4d209b8a47645ac4206544f6aa0833fbd833d8d7ecb51380ceef60833b80c199c069748032f83167a7cf988ec832d97ba5720cae,0x34d81a3c91d72900d4600d0a069f247643069b08ec834b81a4c0d1e41b0c01a1c080dc23103458dc38180d164060d0e0e09b8351168695c893483418b6a5aadb,0x3538120cd880d3e06932489c8]) (by decide+kernel)
def stopd7_6:=stops 48 [0x5d961c28f70cd2c5d94a962ee1c47f2430b1ee08b0a3ec1168c7d920458fb6008b1f608b0439f61ca08b1f608b5a3ec35c1163ec116947d0bf822c7d165838fe,0x7d1fc69cb1765855cbd09d2c5ec3a8fe7ca3f8f0962ec524b17c5834cbdbc58bd1512c5f4398fe7c63f84f962ef6162de8162dc4a4b17610658b7d458b71012c,0x427a17c021e4be5491dc245524b700a8eb0fe00162a0fe9c002c4fe437005f17f802f8f162ee6162fa1dc7f2]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 304 419 [0x16661e5a09a4a27cf50442f60b828140793edcdd6b40e6a034f81abc36e1eb48e43cb4508806a14835781a6c50306ab20cda8326c2fb0f3e6c30fb70cd87ecb7,0x8b22116ba8844f64a79b7420848d65506206a060bdd4294843da102844381879682100621566a1488f606213d9e74205088072e18aebfa852a14a10af3142942,0xc5c36cf01a7822e3a6c102108202718226798e0218797cb59f50be5b6e07ec306b31bb50d436ce8336849c0fb73712b882d61c100c9d3d904dc508b5808065ba,0x1beaa9]) (by decide+kernel)
def stopd7_7:=stops 48 [0x304004d8c048803782448d401fc122180044e8247a17c12203a1fc2121b25f8087f2fe8001093dce001093e8424464be010fa5f275802fa1ec017c22e00424fe,0x889005f008872f8044297dd0704be883005f2a7be2dc02a697c0152cbe0e7005f848808813dc244e003e8244008c9fc1222b600fe100106cee0911000524c122,0x600f8227401f7a3fbf007c293611700f8fe7dd0be00fba1fd59f2a3bc905f16e48201f1ee01f13d9eeb89dc01de209dc01dc14e4ee00ef00852b0fe3800704fa,0x7d00526c1ea01f1fc1803e149b0]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 194 395 [0x21b43df03b6af10223220d76148d5938a41adc00d7611cef9e835b84396b3c4255f375fb41acc1acb51ac336440221a7ef86081ef9b9b3be1cece0194d89eea2,0x63840d864290d38ba0d8afb4f6217d21e74ca2325a88c835f812bf4f11ac111944642ded113a39e6ca339c421b4810d821b670e21d365188421b10da2325f678,0x1b2c0d96122320d8e06c303]) (by decide+kernel)
def stopd7_8:=stops 48 [0x4e1360eb00f8fe7401f0a4d8e007c7d1c00f8fe1197c5f001197c7f007cb0526c1f601f1fc2b601f1fc2003e14930800f8526c2003e689b1800f8de00f8344fe,0x424f3803e1493803dd147b807c2b224e42601f1ee8003e149389f807c7bc46802fe8007c7b8043b2ff5007c7b807c8727bc45802fc85c03e3dc35c03e3dc03e1,0x549f41522325f008952f856c2a4be893005f054f42f8044897c14e15238ef2df1bc73c00e37eb04295eaa200be00f893cf73c01f1f61b2f8bf88f005f807c29,0x487a5d84288197c700]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 210 435 [0x988bdf04c932f7ca6c40844a7041abf9c030bdf57f39b6746feda9ecda0a7df44c64e55e69ec880ce3ad68ac94531b4931b4b14d9283511341e3280d1ef7ca2,0xf56c38839d0e9b04d08841c2a104382026f28500d0da353d96827df662506ceb5d3d33128ef95419ef8a44cd628336a8327bb4b6d27a4d61c53696da0adef8da,0x3d88031bf56c12b61c5539c421186db]) (by decide+kernel)
def stopd7_9:=stops 48 [0x9ecee0a71000725c14e304004ba264017c14e1ea00ee0a7235007f0538600113a353fc00fe897005f05388b803b829c6d401fc14fd0be0a701d0fe0c15210fa,0x874c01ec3a60201ec3a7f801ec3a60071ee0154cbe00389ecf70a73400725a9da00bf0a70f30077c4d802f829c3ac01dc14e7001f414e7001fc14e00464fe100,0xc9044003b8404d80ac970add62f856c0563f9554056378e001c33ea284017c0227cbee83865f44e802fab0e1c33bcb7eb15ee88fc01ec47e0201ec47ff801ece,0x45c0563bab742f8056e87f0043f2f89046003d]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 219 448 [0xc429ba7419b04c4664535664106e90206f8f50354e6c550308c0ea1b04ea29125a2f2242b32900680d4390c304d0188101821510910836aa1b35d089b8853643,0x5869b44cf5100988f48a289249406ed57655a99d0aec8aa026824c0c48370e1b4213d8a6834cf62b690621d36e9b3a35f510537197a88336a9c329b0aa5ea086,0xce21428aa368]) (by decide+kernel)
def stopd7_10:=stops 48 [0x7706ac10fa2d1085d802e1ac7787580ac771c0158fa119ac5f00119ac7f008a52f8400ac392e18200564b8c00ac6f07a80ac7711a80ac7f008a32f8300ac113a,0x74c87f2001d0fe01d0234fea403a1fcabe00be01d1574fe01d10fcfe01d156cfe01d1564fe557005f00e88567f453802dcdb43003e8b86b15f5a02a3b835654,0x83a17dd0234bea5d0be55fe85f7455d2fa2b7a17dd10fcbe8abe85f7455b2fa2a7a17dd1564be557e85f7442b2f8074147f00e918fe2403a1fcc00743f8]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 240 455 [0x55f104b8bd81cd218725c408350bf29fcebfa286d545ce1cf68d7108bca690f750a89b75e8dea236203a8c34883609ecbdb568235e510719c3882489679a8aa2,0xa06d06ea31722e7d5538bd4361b27479c857c6a1b11b57d508b894e57d09f970d889b3aa6bf29c06be6d3e7332d2d44e850d96be2a88b4a02f5f2d48406c6fc,0x2a33a5aa4a6ea217365195faa670d88361508f4a1]) (by decide+kernel)
def stopd7_11:=stops 48 [0xfff839c01fcad600be569005f7ebc00fcfc002dcfe567005f171fe007f08b801477121170077005652f802b197cac200bee828bee918be25d0be61d0bee990be,0xa50077052801c7f0c0a5007f0600272113a1b70c00ee2030c00ee8b30c5f082860039361050c002274180040844e0345897c1061801ee8823f882801c7bc578,0x113a60180044e909c3003e807a50774e01e8ee01e871fc3007a3f800a1fa3f8c0407a3f9104017c88203d1fc1807a089d08d8600113a0d16a5f05280147712,0xc002464e8906]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 182 464 [0xf196f4ed332be078284965009c261c422ff349886c5394e930e20ed3678df4798e946a2fd250e22fc133e5a7a2d0ea99e9be53657ce3153a5ee4d9502f512462,0x4a1c6712c759c0dd2e2432fcb8906704d21f2284afc938a69059405efa10892a41e7be144098a61f9ccbf3b64a1c420e2b725f9438841c4ca4bf477cc630dcf6,0xb797d8750bf00c3464]) (by decide+kernel)
def stopd7_12:=stops 48 [0x8a7d2b7802f83001c29361310c00fa443005f061132f83001133f890c0c01360c0022cfa56d005f060011427538300089d060013e27419e180044e830008293a,0xbe0c16e5f060016e7f13a86007f580c00fa573005f04f86007d6c0c00f6a01801ec3fa18be1fd0c00fe0830c00f6d41801ec1721801f4ae200be007c25f06001,0xc00fa005ba5f060d92f83000d93f88643003e869c3003e83001573f02743003f0308a97c18008a9fc1839c01fcaee00be1410c00fa0c0034cfcbc1801f8015d4,0xbd86007d061ff007f1e0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 359 478 [0x542048f7ce812a83df3884200ea7397e5bc1a9983533e841c0c6a7b94c1304200d73a05083da67dbc11d0ab98edbcb2994107380609ed21795141f618dbcbec3,0x812a83d93a111d28249b26059f98196d0cc4851ae8a780620d4f62fe86dd42fca783cebfac536f19c42a398e9396f0442a598eab7d4467c45b4f31d17a422523,0x134ce80ea92c2fe676617f27448196b3c15bd9c4018c6210703b633f32de73f9d0353d8af2774c10b2902abe7e61632065f888457c108034cfa7834332de3bce,0x154b638922f2d9f9a3c9d16f56c31367120915441aff6e130686608e96]) (by decide+kernel)
def stopd7_13:=stops 48 [0x1eda80403d802c097cafe00be57d005f008038526c015ecbe24300404d95e4017c1ea0051dc483d401dc1ea0071fc303d401fc46a0051fc488d401fd16e00be,0x519e6090033cc001c6f981800df0fd1800f78b91fc39c0403f802c297c0200699f9780403f02de017c002de01fc6e700be583005f6c0100f6a00201ec10602,0xa27720001a27d000d11c7f0c001a27f45d802f80680d1378c000d1378c00085370c000853783bc068378c07780378407395e202dcaf100070a49c90c10012730,0xd1147712001]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 223 489 [0x518c910d82981a79f4018855030f214fa99f0133e247b3680436213da18794840bdb7e89b7c1310d436c649669b2f227b24c1d668a049a02c45a880f3fec6a1b,0x228c4718aa5a902aa50ced41d440651ced10837055178914c6a6bc9304ca499404c52313389dd45da45318c1053a4a842d298e5a77d5b5f0e0857c930e2c733f,0x4e0e6853405116a20e]) (by decide+kernel)
def stopd7_14:=stops 48 [0x10e302002c3a346037c400468c0800391e3030400478c083e737837c4003e841f397c2000f18a498c001e33783f4400149313f88007f07e8c100136301fa00de,0x67180028de3048019c61800378c20006f180011a6f18a400de300111bc60d00378c001c6f1800d0de312001bc60600378c00086f180400de302000a438c12100,0x132f84001133f890c10012610002f4ee1d1005f080010525c484000897021000525c4810800971ba802f8400d0290e2420068438400d0391e1820068478c0014,0xf31000ee2420034498f64017d204001493081]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 469 501 [0x4c630432871151df34c38829460884237c71420b3725b28c42f18c10ea22d9461ba0e2a9df2d13d135928c485c826284bec80a690a74849aa89ac94113292c6d,0xfe95204fa51614bd95513b902889e4a0ea77e8e683db4b111904dd094e77c0cb10f9129cef823700c1334ce310aa63a3d180914ce312b12258c4026e99e918c2,0x91cd13cd3a953252ef874cc5b24512463177c41c415499370c7458551a43a88a28f350dc51e69e16210810338714592c42832118511429ef806513f99f9e38bb,0x22819b914c5ce4454e5055df11404577d2162610cc12b9897cd4995773efe5cc3c66859c5464b197928a74872930e5bcf1c2a9725a51532544910a11293393ef,0xc48297cea26784f28ac328d32f9f7cf668a8f37d9a12ad93bf32425085b36742afc8901870cc919117cc9293199272afcabf2673e399acf966083102608e2297,0x5b36710ad6638725f311145c643896492f9a004c5328e0c97c]) (by decide+kernel)
def stopd7_15:=stops 48 [0x84003f84073803f84003553b84000b73b8400147708001267f05688007e05688007f08388007e080028a770dd802fb608007b501000f6100070a4984001c2936,0x8053f3fa2f4017c0070a08949ca5c00e3dc63c4003b84001573f02744003f02744003f8408a97c20008a9fdb840014970718800292e101ce00ee101ce00525db,0xb022cfe201005f181802f9007d803e83ec00e3f8607d803f83ec0043e856c00a3f980ad803f900ad803f856c00469fd4856c01fc2b602304fe8bf15b007f0ad,0x1b002c3da800587b005838526c19a0161fc01624be0]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 218 518 [0x6bd2b1228922840ca49508a3188a9050e229b88030140685f87320a4105671d15457e40a31890842b8bdfc4c966b7378a6fe6404e3ad610c6542421cc8a815c9,0x4937a8189b5926dabc3674181b4b54abb25b0e20e245b18caab62045b122d885765145a675a4d2565e515969a9ad6792880a08217c0821bc10b61ea90e59ad92,0xcf5164901164957645aa4b71086cd806ce0186accdd4cf9b77820f]) (by decide+kernel)
def stopd7_16:=stops 48 [0x3e802c597c700043e8e02007d003052f8008c8a3f8008cc63f89001193f98001193f8046297c0230cbe0e700b0fe2e300b0fe0ad00b0fc10700b0fc44500b0fe,0xf675a801ecb2200be5c7001f4b8e003f8e1a007d0058f2f83ac00e3f9d001c2936380071f47000e3f8e00687d2c6802fa41c007d0758c007f3a2430026c70600,0xf518e7001f400de4be380321f4b2a00be388001f46ee00be3800234fa7415a00fc7420e00fc394801f4700223e9d6c007b3aa000f6380151f4b2600be7410600,0x7001f49]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 305 541 [0x4dcb966a4b133f0364f5064d3f7d06739df0e7041ce06b9d094e77c435e9ce1ccf9b5527367edbb4aa4caff25366fedbef8810da0e37b28336d1486086c116d9,0x829a41a368e74539c452e0552e20dd231ea0750d94606119cf539fbe0988bdf04dbe6996217790e21a7ef807503121086c386f2db3ea086d2057f7c13a88bdf1,0x94e77d069f18c370673d1d28aa7a5188b43890bf82836c049b822d10e9b9388099b053602430a4b814dc386e1b1e7956c04c531339413132094131120840098,0x286c40aafd]) (by decide+kernel)
def stopd7_17:=stops 48 [0xfa3800de4fa380167cfa59d3800fa386ee00fa380166cfa3801664fa2793800fa38b2e00fa3800634fa3800814f83800814fa37b3800f837b3800fa381d200fa,0x383d800e14e13624300384d802d297c1d60051dce839c01fcb4600be5a1005f120eb00773a001a67e3abc00fc74002dcfe380051f4700463e891c007d303800,0x454bf19f005f820e72fc00a697e082dcbf051965f828c92fc39c0383f80069b83f2f00707e000b7707f05680707e08380707e6c00e0f6a001c1ec10601c1eda8,0x20d92fc01be97e08]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 301 557 [0x13d2d97e5a36c4c8bf964e214d8561643c718590dea62281f5cc230dc360abf42539df032724cf6a2e710d9389f39e4f6a08812fc49f36b9d21a70bdf0a830e7,0x70a69a3cc370ee610d2cf432d26ca77d23153946524a1b3d988a0627a5b0423be202fd0c949b2a4622d9ed38c8c86c12c5fc0c047764b616250d9462e4dc39df,0x37935050460880a08c11a8220e1cb3d537921182231822f18c111027df1bc92f7c2310bc481ecc8794099453479871070dc5b650833013a724c5a394ddc869a9,0x1b122061ee7d49b33ac999d667c0ccf867c44]) (by decide+kernel)
def stopd7_18:=stops 48 [0x2fc64c007f0c0d92fc90c00a12700d8b71816e5b8c0016e7b8c147007f124030024e27e3001ee88e00bfa03001ea1b210bf115085f873842fc2dc217e00c1cbf,0xee28e0071fc8000e1493801c1267ead3802fc2dda16e002dda1ee6fe00bb0068a5b8898a2dd1247f4491132fc00898a3dd8001133dc8546003dcf0c007d80299,0x21d96f40021d9eeb523fea0119a7b801c49e7b9e0038fb0c90038fd980071fc1b238bf1a31c5f9c0802fc00e14a1279c0070a49c036147b801c2b224e4260071,40]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 229 477 [0xd33ad98df4123e091b6b359e226d20f8e07b703c391295610b64da53694bbe90122e74c244cadd62678810c291d2862e712e243850ce70aa90328621f3ee25a2,0xf046e854a6a060a5c84339bf5f769b48bd9d77c342ed6b2d49b4facebbf6a4ed0cf3550248ddf09230848b851d04878220c10c64da41f2c0f76078b0df1db3c4,0x8226b0341e125eef8d3ea824addf1a7aa7a0e5501246ef8497824addf111369087354d626d2124e092777c1326122e2d1369086f24081b0411457c9c21ac37c0,0x208a179930a6be6b1069a]) (by decide+kernel)
def stopd7_19:=stops 48 [0xe28e0051dc7da3f803ed2fc3c401289fc14a0024cfe0f10a5007f09ea0006f185802f63447f0ad006127e2d6856803f2906c97f19e00bfa0016acf6a089600f6,0xfc6d8fe7800a3ae600147746c8fe0075c51fd1ae3f805b52faf0029b3f1136f003f002d997cb623fad885b97e16e7c65f85bad797e002dd6bcfe8d51fc046997,0x3c14200fa3c4fa5d9e3ef2ee37c364bf0d98dd2fd6e47f5b90d92fc3649f4bf0d930d2f8006c9869fc82a3f8044f2f427401c19f8b6e3fadb88a97e22a7ca5]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 290 588 [0xcb21c453d2f66c436838f4484e8b6a06c1481eccc3b582974508806c98c2c8a13ab369a0b404d30914c28a66ca30b371a86d2a819b10d86b0c4b517291035f1d,0xd956d07db9b8845ac420606352abddb551319a81a63207bb30ce7014220195d3188929d124e6b25642894e6917f4a98c2c870446b1d59145b882b5eba86e875b,0x1190904a7d41106e9bd125b73705705ac428374c28efcad7f704ae3535a1437f2194d6b5d3d0ac4db9b8aa6b120377a4b6d579f7db98abcfbb38a5d2ad833952,0x1d362642ab61f33]) (by decide+kernel)
def stopd7_20:=stops 48 [0xc1825ec788ff1de3fc768ff1d63f8418da96e17236a5dc748fe4845c61ce36a1165d924512de39c7f8e51fc047197f1c200bf3c00a04fb3c00914fb1a13c00fb,0xcbb31509fa815e5ed4c05b863d42dd14ea17750da4bb5bfa85d9c394795e484cea1ef516f4bb3851332dd6eea17678304bb8f51fc69c304bb09d0c12f63cc7fb,0xa84a65f2e297d95f50e24be5c34552dce15704b7b150bb083a85beaa85b85cd42eea06297626350bb255061ef5022]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 272 599 [0x3a05101c92e80520dcba29c105ea7b14119ec4f6ec231be407350dc6a40722206c14817efaa7df1dc692ce02184b583d647064a803402f44250612ce4d2cdb85,0xe080752d045a18c64b8b8881ba8ae3b1066ea1b0406d5c3167c5c3818d4368386d1e24e321240f2095c416b04018aa23581d5bb7d290846067b0e5ba1021b3d9,0x7182e1fb10973067dda55f13e321687025bc2e212de03571d903c9b38c170362206d01ba86d070d837f59b0e063e]) (by decide+kernel)
def stopd7_21:=stops 48 [0x24e4900999049c4fc4cc81ef20240bf5cb1332dcf542ee3fc7f3f31fea4c2fa3f47f8fb1fea04e97b5086cbe141a85dc7c8ff1ee3fd4bc5ed45c92f8a3d71caf,0x902fc41c595e52220af243041049cc101467982440cf303081be1fa3081ef2123f84186207bc838ff20a3f948b22f88544cc81ee784cc81f720640bf24266414,0x148ae697f21a3f985902f642c7fa43aa5f9bf902ec8546103dcf0c207d94c902fc64c207f121841424e4900c209389f8c207ba23]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 206 604 [0xf2715c16b5609d7166dc304fec8908bd4485f59f704246b419b275ee9bc916b5694d971643f7ee8408870d821bc7819ed0c6060bfb220440da036ae1cbfb8503,0xa45ece074ad4faceaa27528c4eba8ddcae32098da4a5ce444ce843272f1c808262a748760866e5bb928277d01b3d95f4204386c4376aa72cf1c48871c4ab4368,0x6c40d86d54d60a41b56]) (by decide+kernel)
def stopd7_22:=stops 48 [0x48a7d9e3f32ecf2879763ab2225fae88fe3aaba25f8ea8d197c4113cbd09d21f207e84e9c6903f173c7f4575cf2fcf101475cc2028ee90f1fef10e903f57347f,0x56bc2ec20de16e172f0bb781fe5f080bc2ede782f8335e176f022cbb781625f07282787d827968fb7928ba04f251f4f3016ef04043e813c107d1e205027d9e20,0xf30166f0a603cde14c07d863bc2cc31de143cde14947d3c1028ea24f041d4f040e3e863c107d3c1050fa30f041b4f051cba781265d8]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 314 361 [0x7f704ae3535a14143219b098b2b70f16681af874192926fdc30261c90066eda0d8fb3dd09ec440336130613660993812fe1097b1445e52bcea0a056b36284403,0xc7f0e208c1055050465508da1700c23100b9ec39cf61b922abf100c4dc40309830ed45967010c263c09a536e12fe32645705ad5a2864d29b70c25ec4a4850cad,0x9c4134e0268c2e04cf8f68266c8265c1336154126e6132e10226e620143fa4200993071021855022807d88aa7ba9ed248cb7a0f710e0750dcf6d181820f3e1e7,0x2823065311ec099318321b921f6e6f5026ac04d183418ba11ba0dc9a8133e0f]) (by decide+kernel)
def stopd7_23:=stops 48 [0x3c1c28f3788925d9218f0f3783525dbc0b12e9e0a197661ef0bb7923259c8bbc2cde08597722af0ab9137855bc38f2eca75e1763caf0bb5d37838f31bd7850fb,0x1252bf509294e24a3851ce4860929ce24a1951dc24a1821f5b9e176f0524babcf0bb782a25d6c7859d07859841bc2cf53c2cde0b8976f03fcba78b525dbcf05d,0x30c871bc60632378c32086f1804c8de0830cc8f60b90cc8fa313645f14fb22f833208b3e9918897c30332089c06c0c8f6dc24a57de]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 292 617 [0xdde9046e877a6a078e5bca0a98eec809b88061bd098e3bb2208c482a8aa08c3601a6743bb2086924da011481167776554378eeca0c7a8869243cf608eec8188b,0x4e88ffbf62b7174227550d10dacfb0e7447fd897481bc1206a026c0c9451e5738462b710905faf12021c287d533a3da473823daa890a1de903116f44ea99ec04,0x16a0a3be0353666f64945510f5c8277c10aa21829b748cb703481109545ec44aa2f6239edca306a096db884]) (by decide+kernel)
def stopd7_24:=stops 48 [0xc05b863860879b21d72f9914d97c62ac8be646125f326c5b8c5d52dcbfd917c0894d91fc0a474bf052365fa9aca2f84321c29262430432498c3214671824c8ce,0x43ee4947f11b2810fb9231fca09c843ec6dca15e40650af9211fc414a0e3dc414a043ee47c7f5d71f575c7f0d8151eeb83603dc360087986c0b0f6c1e8b716b,0x8f860c13fa4a4317c2861825f98786097e36e1825790186095e3ca1825f9e16b2ed44c7f16b985f04186287ba12862f8349397c53d]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 307 622 [0x354d0206c103612e081b0429a6fb3d130593042fa286eb678aea297221b10cb433e02f9f379ec14c4549856cea026c24a289ec8a622a4c71a428234921411ab9,0xc12118e7c8a05547824afb1b202e8145a291edf52d2fc4365a18465a1196db9ce99990f4c6ca10e4c876e4e8d886e7b15b92d2746ebe31524e1196d4af871080,0x81c438fd48a110e3a52138221041421ac94811476641040c104bd869c8b85bd4b4bf10805c3365fa0554b5f6966e450801314c3128817e9e1908c7e25140bf43,0x6c2debf697f5fa]) (by decide+kernel)
def stopd7_25:=stops 48 [0x97c1021165d84085897d3820421f61021151f299a1025dac081087d080814c7f70101027f08081087d2ecaa2bc344081089c041860c13dc304d8609fc1a4acbe,0x9431509f63ca1a4c4fe1e50c38f71e50c10fb92f0c10fb1050d10227525a3b9e0812ee604097ca2a3fd80812ec564204be0830812dc2e4204bb0ff0812fbc040,0xc2167d8688272113a0d26610fb0c272102ed321b70c10eb2030c10eb0c71e10fb0c71e62e7d94e86087c94e86087d861a92eca7430d49f6bb62725b8f28e2dc7,0x3221821e61842c21f21842c21f62e218bb1710]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 225 629 [0x575ecd89ed23d5c41b140a5d261e40436aa23608220d88b7a1012daaa9efd8f5cd4b44bf76f5fc233d9cf53d8463f32914283fa08c81a6a078139ed1bf61bb70,0xdaa9ec402629876e1fb065a429241d304ac9814923a6159303f607ec2303f61c4200fda0e06078181e0607876e2113dbd0885080c1342025b5429a786601924c,0x71080328c0fdd41030]) (by decide+kernel)
def stopd7_26:=stops 48 [0x717f26e2165f98c88593e27a2164f8ae88596e3222165b8d598c93e27a3564f8d58ae96e3223565b8d588597f26a3789e86086d89efa23c4f446c8f0c2ba10f3,0xec30a1c9e9fc61e18884fb30f0c10fb93b0c10fb11b0d102274236203044a829470a39e4e47f2430294e74f11fcc645749713d15d25c644c649713d19125c42c,0x88f1431c5f8a192196e2864865fca18a196e487e8b7143243f47b980ca0fa3f8c0450cbf0d13d044e8349f843ec406f4112a0c28610fb0c2864867b861431d93,0x16be8be9451fd3cc7f31e]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 215 471 [0xa71e13de48548953b4815510992aa78af52d01a9687878912e63c4796b38a2d42108552d67c781b8465aae2282d0af82aa5b688a310bbc8078fa96a28c489c03,0xe3ea5bad1bd2d7ec366bc7a3581e14f292746ebe1e5257cafa0fd87105f8061eb283b709f302e57c0f09f320edc1741e7ebeedc30272a7635027bc8548882842,0x274edb8f050283d245082]) (by decide+kernel)
def stopd7_27:=stops 48 [0x2210fa1c50c10fa0af0c10f80af0c10fa0af0c3527d063912ec2bc3043e42bc3043ec2bc30d49f623e18a84fa2550c10fa11f0c10fa4590c10fa3de8ab99e8ae,0x21421f42e218214fa101821422741b40429bc6030429bc2e22031f41de1b41bc6030436c3042843eec060bb3e8317397c13e182ecfa5dd0c5f0608176993a0c7,0x9d080c105254484060895080c11327430406089d061880c113a0c8ba10fa45b0c10fa101b404468c06f880c8d18101822341be2031f41b40689b41821471fc18,0x80c38524c8be18be243040649840608b3e8744317c20304f8]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 328 476 [0x5e13ee15531c0ce7139d08e7027dc20d3768c106a092f0d104606b9c0436a068148d39d540c101a46d4aa00d230308c0c41878739d6310680821a45251094f10,0x8e909ff0217d900c3741d12c748208c0c4203a240e89f6205e738b9c27fc239c027ec090827fc0ad04209fb2a88304350889056a18c42fb201806846a7b35c41,0xac662107259ccb3985098b5981416b59d7e80a170142647a393ce6fb0a0f0505851c9e734281cb5c41ce01d4f66eb9c8890dd5410c3826e2140663a410460621,0x33c839156cea050d8ca9c746549d1204e14260a1b0654857cd34d227b4200d0507]) (by decide+kernel)
def stopd7_28:=stops 48 [0x9ac2f8315297c1960459f440218be18196044e830c32c089d06461087d0609b1c7f0609b087d0609b2a33f8304d8ec9f5604063e86ec317c13e2031f41977cbe,0x86087d12181822661820589f486a1821f48661821f44830c3044cc30436f3e834408293a0d102464e890688113a601a2044e8318d843e97843043e9e06887d1c,0xf3842ed794217618e5421f62921821f5783043e6f06087d8a886087d0e5862ec72c3043ec3041f53ec3042373e978c3043ec5643043e820c3043cf506087987f,0xbd610bb5e9085da31862ef706087da]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 267 391 [0x16e21f66e0188422fc4f8c65b84eb8e79b31079c897b0b767a0a2306cd0a231a143e115f8d41a9ce273208276c1a40bc4142e252438904eb8a0fe083112e70e2,0x30547fec2fc3afc0c7942428109ed05554f6814bd822043b99850983c409cf0441a18a8ffd85f875fa052f608810ede14160fd9b821f52088343b796fec312f6,0x2a7bd40c11ec0c0fa81857ca469ed07ec13da10068423dfb0e210064e0aa7b3da31e56]) (by decide+kernel)
def stopd7_29:=stops 48 [0x4fe0c162a8fe5c182c4fe311545fae3112fc4d43043ec5e43043e83243043ee606087d16e842ec284217655218bb2a70c10fa09d0c10f909d0c10fb21b0c10fa,0xf0c0a12fc3362dec0c0c7d8c1590c7f0c31d2fc2e46063ec607f863f8618997e33c063f8614f97e1825cb70c116a8fb5c1822cfb9c182c4fe0c16298fee0182c,0x30e3ec56430e3f8c74717e1721871f61fe1871fc62638bf9c182d4fe0c16a98fe0c16aa8fe393545fa218e2dcf0c0c7d8c0c5567e8648c0c7e862992fc64c0c7,0xdc1871ef60]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 263 480 [0x8145eaf851588f81d40c0d0513ad25c0c65f9c23e065b1f2d18cf691385b84f18420ebf028c67b93b23216e07822043a88fca08c5eea5b880347ba9efec10803,0xe99d08685bc909cb4d64e2a70c40b5851fad0b590286c03c589c1104f786fd7cc28ec051bb58519b5d0862ecf7271d8a0e20348300cb4d61af326b10812704b7,0x3b41db8bb2dc7596aa883b72dd65a06253c290d68af10d799a91f41af32b5c7d06bccb3d072be4e99d083f104e066b2dea5a4]) (by decide+kernel)
def stopd7_30:=stops 48 [0x8ff2963f8621d2eef0621d3eef4a497f28e3fa33862eec063213eec063973e827c318f9f613e19194fa0c90af3c1871f61921871fb3030e3f8284717e70218bf,0x64861e73ec32657cbf95d0c92fe56c7f1231fe5647f9571fc310f97613a1887cfb09d9552fe54c7f0c6465dee0c6467dee0c3ae7f6e9512fe53c7f0cbda5f4a6,0x17cd1b4afcc5d228f71198ba4fe2e95f12dd1ac6663d51ad7bcb7cc1625f0d9ee2f658c7f1b3bc5e921b3187a864692ee5847f0c3ce5d8]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 273 657 [0x88401fbf66f45a07d442553d9381ae71b729e57e93db20681fc2dd53d6ba42f408253825bcf65964e8d74f1a70edcd7ac271c7eb10085a4e46d28443a5b4232d,0x38adc6310eaca5ec41c0fd8bddbec5ee8d61186fd832e29b8916b010361c481440921c4200fdfb17b85a1186c388401819ac0cd608deb5d4f7ce242102881243,0xa081303cab7488f6026fecd47f64a7b84e7d8f7c845d2350d881b010db3ea37c902447]) (by decide+kernel)
def stopd7_31:=stops 48 [0x61c28f5cc3851ee486663d490ccc7b88cc28ee242331dc2330e3f04661c7f0c1198fc182331fc60466378e65515e732bea57cb3e62de597316e1ff98bef198be,0x90c1101260f51c28e70f50b52f890c0f539f7662f438f317b2d798bf149cc5f660d32f6f662f4547317c6b23fe63592fe5a47fd998b7a198b7083cc5beacc5be,0x12fc9770075cbe9731fc826017d2e23f9aec02fa5bc7f96d1fe0242be0362de004b96e2200e1493085f72f8]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 234 664 [0x8da12051301381e55303c931282a640d258f24a89950262982a689334c0a2b9c957291150aa082e3255c26a238c40aa144021ed1b42463fb041227936119184a,0xba88985c4b3d531327098df0bd612e8d8175f1326e9d404d899028c4483a709888b7901367e4e311467a5016f221181e907048fa502034d205348484095410f6,0xf705c423d881b0133eaa099f4810375421b2c]) (by decide+kernel)
def stopd7_32:=stops 48 [0x5695097608a84bb2550568f72adb45b92a82087da37842ecab421772f63fe24857954e22fcf09d957304ecae0427610fb3027647afd842ee5e47f9771fe5d47b,0x35c964b72593172ec35c3b4b79831fe6047f085ce5f822e72fc7141043eec12b9772fe3fcbe8fe15e0821f2086a4bb0af043527c9cd8d4976602bc9f302fa4f9,0x9851fd80c7f601085d89f87696e73aa8afa01da5b9ceaff95fa83b4b7f01da5f2e2af2bd7f4abcaf0462e5d92c842ec]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 143 637 [0x2abc08dbc326c4c796d4366de194095448a1c10d01d083f61b343f669b0552d1fa90108cb4d9a6cd39c0c3f3e6e6335d4b508312140d248d4b6a065b882b5a42,0x10288fa1071e19f6802acc25502abc2402e80ab3020]) (by decide+kernel)
def stopd7_33:=stops 48 [0xf505f94e17217e5788085f95e17fe0ae0bf08a8ef1930bf0877820bf087d992a22bd8147f26b0410eb0b91612ee6247ff02c25f4c38fe2c21151f63262c210fb,0x2fc21de1ae17e5386b820bf39c105f843ac2fd80caf98d0bf2bc2fcc9421dec0a17e57992b0495f31617e57b0395795e27e17e5385f84995e1e217e57d00bf29,0xef15d2dc3bc42cbf99917e65c5f6111f58447f9951fc4ac354be9931fd83d515e8e688af0d548579a60d2bd730595e8e610bf991085fa38842ee63c]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 154 684 [0x460a62014d6386cd66994b013114101bcf89013a1d62e6d08052053afc7e5d0026b1d0eb0170a09070a210836805c1751f10151ed1b43181a78c41825ac5d11f,0xae2282d0afda338d4b59d206a08a2d054c40b9]) (by decide+kernel)
def stopd7_34:=stops 48 [0x2fc10b89766021421be6010429be2ba10a5b8b8e827cc0b893e747a097307464b9d184296e743a097307424b9811d278e7f413e1de0b41be60e7c9f301de08df,0x99b1dc34470a39c2d4344be2430344e715dd04b9815d25c647412e6064497d02164f9810b27c6af413e606ac9fd810a5b86684297e10a17a57820851c7e8b88e,0xc9f413e60c9c9f3271e32dd1d7413e611d49f105d628e7d05d64f93fe827c3f466835cc07e8a31cc17593e609fc9f301fa30d799f17e6745f]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 213 638 [0xd4b4489731e23cb59c5168a04167967c781b8465a901a42eb2bd818bd0846061432d4ad0d20e70a954408c60699d63ea5a201a96e3ea5a022037408b44630303,0x82b4d4e0882e593912167908c59e46b66a0569844448569aa204fea22d1bb90e2226443772838d1c888a940822e46a056796e90e20acf0b749192953c57a9680,0xe08465a1c108cb6a]) (by decide+kernel)
def stopd7_35:=stops 48 [0x4050a346041379ae6041369be607e441be1be8ee20db302070a41cc121821070df104de7986f8826d3ec7e437c41f61be20284fa104da5f86f88b86d1811c8de,0xe6060437cc0618437cc44278c44086f182b1086f180428cf3048119e6010e37cc0c046f980568df300821b66037c4137a266037c4136a36607e437c42366037c,0x523cc6c25cc5025cc0e1463981c28d7301e647980cd27cc05a93c6093431cc0e686b989028c73032a4f182430c7312061ae602f48f301164f980828cf3048219,0x602b49f3020e4f9814]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 457 693 [0xe2103501377e4a3bd2060c9c6204498705e491d8711b880e9e2ecd31616623946e248980986ddcc1120848459ae4050d42869066f8865212285863188132bc62,0x4240cb06dcdc030e2a6093cf21c46e203a78bb64d31128dc41bba68130dbe904026e8b374855542868106ec48710efc883786214ef30dbc904155d186e80c190,0xcc9a654cc486a98580c17230521014895da982a42d2c762446e85fe4a061c46f51168602669a4ec9334c63a4c69014d13044c6124c7928c948195323218eca86,0x8c14dda76232646a5a09126ad30ae8cd4bb9eecc32e4dc97621028ec6069763399721c46e0ed3c125a60664b29369926a98026626066cb1f23b14f1334d9328c,0x5a0614c1321c6730e429e62482316522d357b30431a4dd90105394bc720a65765188c691024e94ce321c6731e6a08bb118c0c118e9021bb0b404c891da822410,0x1c460498321cc74]) (by decide+kernel)
def stopd7_36:=stops 48 [0xe149312181462126dda09f0e3d04fecd04bd0d04be81c28d7d039a1af2066835c4681c2907243046841cc6e1467980e3146798dc4f980e327cc04993e603c49f,0x10112b0420a0a4b890210512e1052d1fc8f368bf375285f08b838524c2184cbe243045c49847214771211c8ee11c871fc304723f84722ed3f84722473f828c40,0x441477121110ee111131fc304443f844408292e24222044b830c4443f810dd97e0840e14938245f2fc90c0421271d1045f821168524e0a684bf042020a4ac902,0x2227c3f84]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 248 526 [0x920168639c085721d8d40b3f2792167e13c9085321da10ec10427845246ce47631816760084b36722292318d9c88210c84854f45a0a548704aae8c7828b41499,0x23ba816a60b570a24d40b4f05a984ea6a05a582d5ddf00b5325df0b4f77c02d2ddf18c43b0102d1c774d40b470774870476815a90e26728c41fd2ad4820b4327,0xce05e8879a8444858582d8c16c622642c1dac8a90b5f058183645c857f836464857d82d7c45ceacc8c9d7985af90cbc86063b0416aea816b63ce477502d6c1e7,0x7b82245216462742065242dcc163e27425b27dc02ddc05b985be42c6c05b780b171172162623242dac16d616f90b0f016]) (by decide+kernel)
def stopd7_37:=stops 48 [0x5d84e8838d3f841048a3b8423d8a3b84361473883292fa6947f10d8a71820d54e71012e5b8c6152de68c7f1bb085f921820224e3a210bf2418620224e7ea10bf,0x1c22cbb9ad1fc230d97638e3021f6c3210bf1c70c3087dcd5842fc48410e3f585c117e35a38bf1ad9a92fc6b4884bb044425d8d6da2fe69c117e8fa10bb1ad08,0x5b91285697a0870a08949c15a14112938208282252b2231c28e704c3a5d890cd897e8fe4425f8d6a3f97e24238884fd1211ad1c7e8e2212fc484334bf9af1fc7,0xc3e136]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 170 729 [0x7eecc131a4ec9f4ea12cdda3cd5e7531e6b1df290c78cf416699a9ac9fe4418d25550b3a992cc6310462118c0ec66e2c95547c26c664b32d8ccb63323996c665,0xc3f7ec3f6181ad65ba5ad6b44253ef5866c384a4d87094861f9f361a56c40243314839aeab593985211cddc466b2809113bc9084a120467a19384f531e676332,0x480d8ff48a26a9d7522d90]) (by decide+kernel)
def stopd7_38:=stops 48 [0x197c13654628f709b9b32fca8d894b76236212dc764717e08764bb2a31d92fc65c717e32e10bb1973a52dc65ce94bf61f1972dc65ca8cbf1971d92ec26ce94b7,0x148fe303ec21f61861f610fb0fb8810fa627085d87d9d296f3721365fcdb84d97e15a1365e88384d97b36a1365fec09b2de804d96e1363851ee19a1365f84d88,0xbf3f7085f8c88b0fe9bd885f061c4587f020b5587f022a52fc11c4ac3f814dd97e5165a3f865ed17e60610bb303285f07887d9761f616a5f3158fe1f61165db,0x4021]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 135 735 [0xd40c3884018a1100cafc55496e7dd46063db24ed2ae8109046d20607860786c04e0e9281e066e5a90fdeb366f43ac3366b37a35d437acdcb528974b5fb46e0d9,0x2ce609dacc532fb81d44f94cf99f0f59bcfa376e087024a32a80309d0f6c]) (by decide+kernel)
def stopd7_39:=stops 48 [0x243082ce79cd1fc825617d3963fce48fe256b0be9c71fe7147f2ef585f4e18fe652b0be2a5145bb1595297f3823f952b42dd604b96e318b4b72016292fe6fc7f,0xc3a481cb70e92072fcb943a4b70e91e92ec10f49761ca7011f61ca1d25f9c0568fb0e9b45f982842ec3a4217674e08bb0a34857851b62dc28c25cb720b1c28e7,0x64ce043ece061843ec3ae217c7221751273cbe391021f4b8e023ece021c7df60438fd30518d2ed707497e1d238bf62f0e92f]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 213 738 [0x3f49c9b03651851012cd0262b28c491883809cc3252609040d813a775a412e11889e66a4f335040d813a767894845b535849d2844030d84ba3605af86cd8881b,0x12e7767388b443a6e81081040823a95ce844416e8305fc39ce16e0839c0c0c0cde7e9393581eba9ac0cde875866cd66f46ba86cdafe6d7fa819ac0c03d66f]) (by decide+kernel)
def stopd7_40:=stops 48 [0x2dc91c18799c1831a7d9c6312ec90c1653d4976187aa40f6187a92ec30f7907061e6e825cb7381165db188fe10814bb381151f6e820c21ee706043ece9c3a4bb,0xf27071e6703a471f6718ccbbec3851ebd870f49fbd83a471fbd870a3dc70f497e70334bb6331fc3ac2d4be3816a5d1c0b52f8e0e68799c1952e890758c39dd36,0x6aec5b9c0b92ed8dc7f38c6a5dae381d27d9c1012ed8d47f5c3d25f9cf05d1cf05f76f05f2e3868eb7490af0eb1c28e7383851e64]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 274 741 [0x10d04ea37c9344ea199348ca52149690903324e7046e0ed26fd21252d205d1d351dcc72580263b4a3d941a552f5f2823707608dc1d8bffbe704cb52bfce7381b,0x4e93941b03326a0263b76062a8eca303044e9397607b26181c46303154775032d18c405463a7621463880c579c61bf3d464dda1553d1d8813a4a433247ce4a3b,0x24228ce7141ba9ce028521d9460652f2068e303146b28c0ea06810cf514609baa86e813aa9225106494972963ba8654829d27350cb908c2]) (by decide+kernel)
def stopd7_41:=stops 48 [0x63d25f9d587497e1d26565ff62072dcb97b16e736167db616f40e16743b16e70474ba3831aa8fb38c6e5d9d4aa2bce2254758419c2cc20ce16e107d8b7d470b3,0x71f62f675fb17fd834cbded78bd35b1ffb1ad97f3aa3ff60ad2f441fb17a752c7a57ce9f62de747b16e75690657f632b147b995b1d96e902c725b9d58f497e65,0x9df1fc3c4e176e84acbe3815a5dcee8fe7041cbb9db1fdd17797db8594bdbc2ca5ecec8fe15a2ca5ef6dc5e8]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 208 549 [0x203ea05e99d85e987750300fd9ac0f59ba5afda36ed2a94f2a042a8548631e59e70bcf09c6075125f243817961202f3c8d9527e20b972375fa9ce087b46d2a85,0x9241017be06024417be11b881108a6e5d02281017b602afd29540bdb08dc1a86c441b103621ba8e6c8aa08d14d4482e9c80baf24084017ae1021ed1baa00bd70,0x86]) (by decide+kernel)
def stopd7_42:=stops 48 [0x7c634fb3910634fa18d2052ecdec3a4bb62f381d27d9c2072cce0749039e6703a481cfb2e538599729c0e93cc3a4634bb63f1fce10396e7d63f9c0932ee7847f,0x31f976727bcbb393da5d9c9eb2ece282966a0670b3387d65da809c2ed3fce1569fa70ab393d25d9c9e72ece27c976713dcbb393ca5d9c9e32ed484e0c69f6714,0x10611c1ef123383f9844707f6c04e0f79f91fe7dc7f9f51fdd10497d3e63fba35d2fa7c47f39b8bb381c65d9c0d32ece5e2ece]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 314 557 [0x8e7a95fd40beb05f380cbf00be33092017c6117e1ba8e9c81808e9c8861a4114376a5d2174a6a21066ea06aa1410eea4bcb806ae8d607b46060b9dda104bd497,0x11be9742a8ce05ef80236cc248ec108d72a811a608c760a5c42fe6c09d0bf8309281108231c6c450202f6c011866125080b3c17f1849409082106c02fac185f3,0xbf308dc4aa05f7846e4ba38c9714080bf303092212023fc0d40bef0c24a10221047d8d8877525c0bf42fe0c24880d382fe309289c40885fcd833847395408e30,0x39c5fed041539f4280f25d09540]) (by decide+kernel)
def stopd7_43:=stops 48 [0x6e75ec8e57cfff22de7f7916e1ffc8bef1c8be5c75a57b229d695fc8bb451ee5dac865b8c0f22f89722473dd90491cb79fb1fcacef17a91c15ed9c16e12ee0b7,0x92d115ec9238b7a07e45f8a4f22fb906997b7b917a2a3c8be35f1ff91af97f40a3fece45bd0e45b841f22df5722df90e147b9219c8f73af5457f2a032de80791,0x7865c36c64cb86f5c6c5bdc0972de714193e48a0cb7905065b8718b995e2e61a657d017329c5cc70a39c90c17339d]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 199 579 [0xc130060781d09408e30302c1c48231204aa06078630302d502d3c0785ff80f02fecb4cd40c0705a58300c17fe00bfb01e12e17ee68c17a0a2a8eca3054b9460a,0x30c7c860f8115941ef21ef222a94291018364ee450a4306c277350303c03ecd870301c09a5918c0c13018060c030e84a043189540b5701e182e6964305c16a60,0x4ce50255120308ce0c899c88424060f9c194267205ad810c1b080c1737c0c2b6b0146c0309d5f11590c2]) (by decide+kernel)
def stopd7_44:=stops 48 [0xea08b0409f27ae07b9b67836ee1b678286e1b47ae0a32e65c14675078ff41a3fd058ff4123fb28a22bee242bd732795e7ae0e36e65c1c6f4eb838520ec9a38b7,0x8bf943d831ca5a3dc31c1603dca160873ec394a163eca16b47d86b942c7d8bf942c7d021632c7d8de822c7d82c058f30580b1f618e08b1e618e08b1f60b00409,0xbe1631eb2bc10b1843ec6f45fca1fd8021cb70cbc05b82c010f3298021cf70e52980f717f2980f6042c780f71bd0580f70d72980f70c70410f30e50c7287b863,0xa12497c08924]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 205 779 [0xec94304cd873fc8650e2a91f0fa9eea0a60840508cb704228cb70a4b525a0458650d3a8898aa7394620d94ba80995412c4829884852c488a05a887ea6569a95f,0xeea0bfb91bc86c8967dc9124dd7e3e0b94dda499b3728618ba090a43a1a49334dd0525a6ba8537ac93d6836766d46ed376826498a66c3f61b0cd87ee53618274,0x1ee204c24c5c34c0ce305cdfb80618197dc4de]) (by decide+kernel)
def stopd7_45:=stops 48 [0xde802287b8223d2fc116d97e7f650bf047f65f9d9942dcec4a16e52d0a3dd2147f2890a5f824852fca043843ec394a043eca5a087d86b94087db29942f89247e,0x7618b28bbb52851ee26328bb08b945d849428fb241251f649328be0e52932bc5fce24bea111fc67ca17e08d44bf045034cfd2829a5f822732fd954a17fb01143,0x69ca2f6f4a2f684c7fd928b7a128b7083945bea945b8e9428f7243251ee8a728bbb128bb3b3945b9d8ca2dc2e651]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 217 727 [0x3e4eb247ede2e4eb36f8f99fb78b9686398cf899f0368dc982491a4419b0dd1aea1b29ad01f522e990a567ed0c5c33618b9b5f031fea2a82823100b874d1819b,0x863f82310626c314aeefd9c60b9b04148366d0bd9b3d9b37547b17f6ffce7cd863d8338c17374e22d0cf870319711ad2d913ff21dbc5c9d645cb799f00c8fdbf,0x420cfa106c440da110cf8a110cfac60b9b041483618fecf]) (by decide+kernel)
def stopd7_46:=stops 48 [0x1e60997c21f40894c21f40ad04149994282087db2e82087d8265b087d82a1b2fc150c97e332cb25f02657087d9e945dd0b8fe2af28bd09d945ed0a8fe28328bb,0x45d8c782087d8ef82087d84e82087c9be842ec96c21760820a5095ce0410525690e10bb19f085d9204114257781043e472c1176cc20821f67660821e6762082,0x4f6015a3ee7043da3bc2e415a3ec15a0c53ee7142823bd996d16e2620ad1e61af6011f6cc63b826632dc35c10459e660e10bb0db085d82183087d029810fa2a9,0x4e056852]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 179 798 [0x6c0c836b8643a46936190691a40cde737ef9cbecd869b3602e01959164cf867e9090d81a3c9ccfa1b324b76e845ac1006aa6b108b70da04cf82040dd4b710803,0x327c1936cfbb0c970649891a4323d9f0322c518836ed0082040811c42973dea080bd40f9c110366c7c032dedf9361b0c874db206118adcdfb3df3e]) (by decide+kernel)
def stopd7_47:=stops 48 [0xda95e08ed4af0e50418a758728658629d60821c314eb0418a1267c9e0568fb0dbb45f82183b47f029968fe523045f8ef82b47b84e82b47a92dda2dc15a14a127,0xb0c90872bd99c21caf4890872bcf020873ac36c21cafb00821cfb2b50410e7d9da84395e1720821ceb0e5b008fb044a698fe044a743a7f06284997676a378659,0x21809424e09b16e30534b79c082f4ef054425f820d310d3f4534434bfa1f045fec0421a7bd00421a7bd80428fbb00a31f64ac023ed858047d89a84395e7821ca,0xf0c047d822992fc602987f1]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 221 804 [0x67399f5759f570487dc5c230d8ae8d868430432d154408102214b9ee22170aa00fdce305cd80b873a4880c3c630327c5358a60186c326c19261439d7b366f03,0x1666e6c98ce486598d0caf48b2841715865583f5865382c491065180333e3624886c492ca9c7fbf3ab1243c328c1bb1021d3ea2570c7f387c5741ec108f704ea,0x122c9ee19560358fd66b0324593dc329c066b032dc195e0cb748b237f4c7edf3476cf437c9]) (by decide+kernel)
def stopd7_48:=stops 48 [0x3b721d2ec110e9768ce08bb049165f8a6a62fca24117e7810e3ec32410e3f436c717e0860c71fc0a60e3f8e04117e0870a5093ce0438524f383cc11de08d14b7,0x6b2ec274110f9f24b643e5d8221f2ecf021475829828ee046465d8cfa82bc67c1283be70cf823bc133497778110e9f229aa0afa2514d2fe88c534bf0429aa0ef,0x13b10bda291fef442f689c7f083885bea885b921910f736d885d8c998d95e4830e21ee5626de5f024692ecc1c3dcbb0db3672fc36c79cbb043ce5d826]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 172 814 [0x9b349335e2608261a64b335ea64b317fe406b990d9a4f309e6596a6a50326fdba61440b99f34d86cd101b14a601809e3c9331e0a66998f1132c93e4b9f0a915f,0xb9c2dc9c80250aa7388b7a50aa2e72949254917bb2249c140a1bedfaf9cb87ce99c689942183b673b70a9a79c4afcbfb0b71066ef090dde124bfb0dfb366]) (by decide+kernel)
def stopd7_49:=stops 48 [0xfc486045093ce0bd08779e1112acf088843acf061843ee8b4217e18630610fe0c39810fe1a70c30879920c308a1279c50e10ef66d085d9e885dd158fe34f10bb,0x14210fa2a90db2ec27496c21f213a10e0cfd3c1051d73020a3b8e55415f78214d9fa396a0af1cba2f2fc224597e51210bf3c3021f653210bf1830610fe193021,0xfe17a579e08b2ec60c22cbe981165f3378fe13e1165d8948459762021165d99684597de022cbe3c1625da8b8ff402c4b7d41625bae2ff2fc212297610ee4bb98,1]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 267 820 [0x44527b8a642925f382c7821b3a5ce08038e64f704d73eb1de73de3993dc5341fb8197ce3181a3c9c9e26dc66b95fc27895535954194a4906caa9acaa0b7030b7,0x858486c67b9146b10520d968197b4fba8adc30539e66eb90b72820860adcdfb363eb3509cd739c7ee4be6405252d9a06bd939cf61ce1ec1d91149ee0998f31e,0x2975510ae1c40196e96b0e200c102d61c41eb15c392f1f2be5b9ac2dd2d6210420d072a842080314834]) (by decide+kernel)
def stopd7_50:=stops 48 [0x765bd1c84b96e12f46e5bd1a84b96e12f4665bd1884b96e12e6ae5b89a85e95e782f4ab3c17a5786485e95f302f4ae0bd0952fc2f424caf1270bd2f82e42f4af,0x8c2dc633a96f2060479ce319ccb79041a5b8c6712dc25d416e26e12e5b84b84c96f0825cb74012e5bd2184b96e12ea4a5bd2084b96e12f47e5bd1e84b96e12f4,0x4860b39ecd9316e51230b7250862645c835313e4ac0c3dc904f8c3dc633c96e166d8b724305d4e720d445f8968c2fc67829f3f8d0c1273f0bc477345e25bb3b]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 333 809 [0x88232be43493f20d7c760219e64504cd9215fa8ec3880cef20ceb53c5ac04b024337c143c38ec31fed9c76066d9169eaa8916b03d0ec16fa447321fe0922907b,0xfe0d0b06838340c57c6314ba2be9067f8afd40cfb22a190550405c2be2897010408d4afd414222b08c112033dc0b835100b9412cf7692b17417c2be8af8d42f8,0x69184d41a3e20390766b15c0c469f5a0346d6d3c74110df019704106868b8344c81422095946200d0f06faa0342c6f0520342d525c6a312c6241a1e15a97419,0x4118df0d332c7b7c4069381167ca034bc1b67ca31e1a6e0d330695834bcec34ac0cb98f0d2718fcf8dfc0e6039c1a558df0d1f0ad033d]) (by decide+kernel)
def stopd7_51:=stops 48 [0x125bb61cd2ddb04c96e4a10c50838c3612de1362dd9ec60479ce4860479ce48604a9ee48834b720da452fd03629c94240312324305dce72465e30e7243049cf6,0x72df717896f60a54bb3c303dcfb3c3036cfb3ccde5d9e181427d8c981427f0c9861a7f0c983467f1217b187392182f273b65053b63fd2ddb52396ed88e4b76ca,0x85a84997fa82d4b7329545fa48a627c7047b439c83da16e92238b7097357687ba4784b96e91a12e5b89884a977084c531b7604c4bb09f1312ec60425cb73bb09,0xa323f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 432 846 [0xac9fe4a53d24fd2529d90b04b13264152290d3323b0531a8ec55898f594c9a4bd04e499ab39fc17285c98f484141a6b2887663c0a4692216e3912a8df28c6fa1,0x3e442293ad9e5fb2246b7cd65a4cbf24b493364e994524358ed9e2453364d6f9ad0241c7631890263ba8b13073591d1d3a8a42ca6698ac7131136fb3d15530a1,0x12ada45ecebbf6a176aa0263b14c7632690cb3447929179141a775c9ac44cb7611895331e5733588281a08358730191da56834041055f9fdcccd91d828d2f193,0xea8e32be22420afa3783ed1b561c10d49927ba6cd63f5940c9ee9f30358fd60844ae2d61c41cab233820f3d958f040cbae54919c0d5b9e4ac783acb6cb922f67,0x694c7938e5440311aed551437e3e5b525c101fceab9116653784b890e75f55f02f946258c421a8aa08682325]) (by decide+kernel)
def stopd7_52:=stops 48 [0x8e14739138e2fc83cd17e783ccab3c1e657879cc2b83cc254bf3c19a5d86486697ecfa3f8668c197c19b30beb019a5d85c86697619a18a5d9e0b52ec3242d4bf,0xa50838e08f67f39c70478a39cef4716e3825451ee41e28b720fa4b2fc83e924bf1471c28e7848070a48cc54717e385dc51cf0870a4c8bd81c28f71c72e5f8ba,0xf39fa1921b638fd0c91c6627e8648d18e3f470f397e38cc4bf9814238fe9834638fe17b1c28e71791c28e73c3851c67870a39e60e14734c1c28e76c2941cf087,0x1e67d2ec32470]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 290 814 [0x98c7fb0d2708aa068fa0c90de2b81bc163e67941b1e67a824cf215d31f0fc8567a88570e20c318c480cf75ac3883142ae3b106080303248910ec40884aa0ed12,0xee75a68cd609ac0d673b043781ab69e2443781aae9e24106a983cc2e4d61b260de4f1221d8876139cd23b45773ac43b31e4e01a7e8564365aaa069dac59c7869,0x6cbbbe34f401afe761c0d7b3b4028368c97376086cfb1dee939a6a095eceb49ee929388af275880515266ec10d9b63be521b2e04aee75a4cc47ca4e591d84e8a,0x8570e20fd98f0d8907ecb4dd40d9b239ae9f4e5b9ac369d68]) (by decide+kernel)
def stopd7_53:=stops 48 [0x297690314af6810c52ec32d215e6999caf28b48579aa4f2bd71a34b3ad208195e49690af0a948579a2e12be9347e5c68b54cf1cf5c68cf3c1b638fb3c14238fb,0x1553bcbdd215e90bd4afa593457926a42bcbcd215e6a95cafa5517cd221a539c89d115e25a68af4858a57961a42bcd52995f4a23bae34802679ffae346784f86,0x91a0caf1fb4857a41b92bc625215e91024af4074857a41552bcd055a439cd055a43bc62cd2439cd246833bcd0fda43bcd241b93bcd0c4a43bcd24]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 357 874 [0x103a291928c97480b51148498f24ca4240b35e185cd441410796088233249a704365a991c9434d089d428543535e5c7850e1411278f74c34c3f35d3e9c3b72eb,0x498539250f4c8e663138993cca288c572972c8150c622f0949186f2a4051021585501bc0a8df52be08aa2b101340a622358c66b56202870a0831e338725c0f2c,0x4ca58a7899b285a728ac2333f911014d79a76fc979f95530a53e8525455617594f1943af292669a26a9ca62f6982c3a713f4c8e64f31586b568438261d218749,0x2af5c9a732d9170420a6b29c16b2d34150c92c2d6d2e9852e3f29a759494fa9c95155a2eb0f940a80c9d527fc83a7486b2a3fe443459f]) (by decide+kernel)
def stopd7_54:=stops 48 [0x3d2d97e44e989f34d0a57ae3434a73ae1dd2bd711395e93e15e35e90af4813257c24857d24857a07a42bd220695e5b290af4881657855a429c2ad215e31690a7,0xb92ec404694b31016872de1080a636ec080976b8efcaff02d2577808f2bbc0d296de0254be85e131bd63c17c5f3e0ba2f9f05f78a5d2fbc34396c44e9265791,0x3504a96fa849cb6d42ce5b6a8498d7d560b7d413e5bea17529f50eb96fa91ecb7d42d25385c84a977082e531b7602e4bb09f]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 328 905 [0x8643a8c1d3e0e9b074b83a4c1d1e0e7f0b8737b189561c960e3f160ad68b34e2eaa203a2c857ac3f560822476f89f898b4ab0e7b073b839ac1cce00e4707218b,0x6a5c0ecf074d920ecf074b841d961581d8e45e52081076180ebf5fd21c0ebb0749901d760e8f075b856a5c101d6603abc075583a9df7323e49d92a24e290f79c,0xd680de08de25ed53c6fc03b7c6fa81dc60de01dcea88103b7c1bcf602f05c631218c5ac45181d6618c483b8c2b52e075f83abc1dbe0edb076b83b4cf181ce60d,0x8aa0868392e91b4484620f5d44657208230434318805e1b44d442f43b52ab2b9483bbc6d1283bad714865b46b04fcd7a508f74dc55b18c4b58b86231d07e85ed,0x120508725c1007a44ba1020a41b4083a]) (by decide+kernel)
def stopd7_55:=stops 48 [0x3b8dfaa2bd255313e36309519e782a8af4434aa8e712d5457a4aa22bc20c23ca70830952dc20c49cb60831672d820e12635c20ec16e10613e5bea08f29e97c77,0x96ec2dcad7616e4230b61af4298ca7a011e539b28ef40254b7a10931af42c16f4142ca7a02d253a23652de809696f40ad4b7211a108d7b02525d95a8949774c2,0x9691d96e25a4765fd3589696e25b4d25f896a223b3dcad515339ee26bb0b7d84525bec08f29f604a96f4ca3bec0932de16c4c6bd8d85b8]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 215 949 [0xc98f00efb023582a99acd4c7d4d0a475491077d96a93558f106841c0c1a81dce0e4ba48c0ee357c0ef700261de625c296ec80bc120da17a5525c107b48974804,0x2b5b9cc407a14a1d8242b80a158e8525f339ace3ea0e8520bba7acf8b54954f11aa4a1066b35342915aa4a7668528d525d8077f8112043bfc87410b549aaa8b4,0x47e01e0631fa14877b9ce62cd6435aa99acd4d666b]) (by decide+kernel)
def stopd7_56:=stops 48 [0x5e4fd3e89793e25f4f64fd3c89793e25f4ee4fd3a89793e25f4e64fd3889793e25f4de4fee1752bef0ba95e78a88af3c34457b448eed1288b7a6d1dc4b4774af,0x65274af09f31f147b98fb4896ed1ed1a5ba4d98f97e13f5065bd4084f96e93213e80eba7f1fd25c2cef1bad161664ff00b3bc6e8978a27c4be313e484bc9f602,0x8a932f928d284afb15225bd47d82dc9583213dcc85a5cb749fb148f349f6952dcc74c84bf09f1412eea347fa8b1fcf05a4cafa8909f2dea1c27cb709fa852f92,5]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 252 960 [0xc62778f38392f39670deafc1cd4453d9703fe026a2b86f42c79ce4b8ae0ba40abc37bba88a7b2e0d8f20cf761bc10ab82e4b870de08551d301a8816b04154bd4,0x7b04dd8ec281a1480d205d22a8420135709748974205d2281a31e06118098b8145d6b117ba17412eed12e842e2a88102042421be21bca15f68cc78b6e912a379,0x1ed2281a05007aa494f0e0697b98f0c4]) (by decide+kernel)
def stopd7_57:=stops 48 [0x24e5e5e1272fb70b397d7859cbe8428298db3614c4f944c227ea647f69b4c4fd81e12eec0a097752e3fd4a8ff6024cbbb056e5dd82c72ecefda64af4a3b080eb,0x92897c1e28225fa868ff53e3fb4f85297d53a3f09e84993e27a1e24f8ae84996e1e22ba5b87888597f5363f9e1452ae60a295cd3a3525dee1272f87b449cbebc,0x15563fd548ff09004e9b70903529b66165925bd538eed461265bd5289597c2575465f095d5097cd423eb508fe1962565f095]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 157 968 [0x1c5e6425d23057a957463c1168bdcd445a16a40214f0d3602df152e850890df0e20f79a1d10bee755515410d070435ce241181d57b0c15ec31047b1022ab863c,0x439c523114d124dd20e2361918c2821738c4182013740a]) (by decide+kernel)
def stopd7_58:=stops 48 [0x953dc6fd04cafab50952deacc254b7ab10952f9aac774af333095147bd5784a97e37e6665f9998ee97e666d525b9209528d3dc6fca34bf6a728d2deab4254bf,0x6b11dd2bf704795e1c611e5786984795f7823caf3bd6af2deaec254bfab90952fc504254bb3631fcd8c254bfab71fc254d3cb71bf09534f3ddab4254b76ad1bf,0x8fed66a08fad71feb547fad31feb447f52d1feb3c7facd08f2beb2c23cafac908f2beb1c23cafac508f29eb0c23ca73c34932beb0423ca7abf08f29eaf423cae,0x56c]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 160 972 [0x29461bc45505f521198ac82141a7fb3134c481051ac75e9d46715904c1207519a85053287d446d20411b0a0780a61f535d40f1049e2521e166ba8503cd2e45ac,0x246b04392e281a92e0918bc828a6e32208738870de22a82fb90eba4380998fa82f0]) (by decide+kernel)
def stopd7_59:=stops 48 [0x4759e0db14759e0a11475cc0a114774c30d14774c1a314775748ff5ce3fd728ff5c63dd708ff5be3fb5db5c93e92ed6e4fdeadd2eeb6c7f6b529b2f9134dccbe,0x9cbf0db3352febcc7f3353312fc68ccd4bf982a65b4c1232f861e617c7e330be9882a5f5788ff5de3fd768fe78ad7e57d758b495cd7a94a579e28114719e0f71,0x20c9e0a13ccf0919767828448cfb3c30e5d9e1870a13ecf0ed96ed823f9e1532dcf09197e7861cbfaf71fc326bd4bf0c95112fccd47]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 422 980 [0x57d92b1526b29cf32865071219c42a85a5af5d929a9484480a835c95c7330c9176522358901506b728440d8a1100d2101e8050880609a414108440d80266c29b,0xf3c04db9b82116b0100d01e2844031103600980bc0a1c7630d2993928545289957cba6094d30a2c2c9d249aca7acc5304b55649531f26b29df328718b9044511,0xdba1154d655061968907ec3dc5535a0cdda6d2160936eb47268ae9b8e4070a9075ea1371cab52f4eba941c5ac141d4cd66d2198b47916b56ad89d426ded239ee,0x5c4ead25c3e4b0c056453e9abde6eb9af64566d12765206671208219148606cc8267125baa4bd42433749359c620c38adcc12441c41eba9ce1820bd243819c04,0x902453c46b11374c309e673a2826188562322d7abc850ea1b723]) (by decide+kernel)
def stopd7_60:=stops 28 [0xe6c32ec68436cbb3c1b610e759e0db3673ec36c3dcbb3c82e5d87b9dc97679b04bb3d5f25d85087b9763421425d9e0a1f4759e1532ccf0508a99e67828454cfb,0x7abfcbb3ca625d9e6c52e8f362976784443dceb3c3b6599e1db0f73ccf0ed87b9f75fa783dcf33ca5e5d87b9229767abecbb3cd865d1]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 333 989 [0x83f2c68d21f7661a6a07e78c99a886700fc70901f6e0fab075044afa9044978783ceb4200fcb19535070791dfb81f8ea81f660fa701f86a4e430b49494f5ad9c,0x7e998790fdf7b87edaa0607c583f6c061fae03e1d96c80607c1b3190fd35b820845ac10060adc308c56eadcb8ec991216e1f7ea820865bd206318c24995c87e7,0x231e235820c3e4d9fc991cdbac5a44154d65506a7a940607f3b1690483890221468f220c29e90fd65938b486253d2b188332c9462d28030fdf07f383f8c4fb20,0xeea4bc3883471d9ac5ae4e2d2188e7480ff307f5963c10696d723bb8a4978a3225dd45ae4e2d2186e07fb84c5a6dc0ff35c52b5820c3e5d7149ee1fde0feb2d6,0x5dd40c3e6c1c1775031d9ac439ae4861f8]) (by decide+kernel)
def stop_d_7:=(((((stopd7_0++(stopd7_1++stopd7_2))++((stopd7_3++stopd7_4)++(stopd7_5++stopd7_6)))++(((stopd7_7++stopd7_8)++(stopd7_9++stopd7_10))++((stopd7_11++stopd7_12)++(stopd7_13++stopd7_14))))++(((stopd7_15++(stopd7_16++stopd7_17))++((stopd7_18++stopd7_19)++(stopd7_20++stopd7_21)))++(((stopd7_22++stopd7_23)++(stopd7_24++stopd7_25))++((stopd7_26++stopd7_27)++(stopd7_28++stopd7_29)))))++((((stopd7_30++(stopd7_31++stopd7_32))++((stopd7_33++stopd7_34)++(stopd7_35++stopd7_36)))++(((stopd7_37++stopd7_38)++(stopd7_39++stopd7_40))++((stopd7_41++stopd7_42)++(stopd7_43++stopd7_44))))++((((stopd7_45++stopd7_46)++(stopd7_47++stopd7_48))++((stopd7_49++stopd7_50)++(stopd7_51++stopd7_52)))++(((stopd7_53++stopd7_54)++(stopd7_55++stopd7_56))++((stopd7_57++stopd7_58)++(stopd7_59++stopd7_60))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA stopl7_0 (LA stopl7_1 stopl7_2)) (LA (LA stopl7_3 stopl7_4) (LA stopl7_5 stopl7_6))) (LA (LA (LA stopl7_7 stopl7_8) (LA stopl7_9 stopl7_10)) (LA (LA stopl7_11 stopl7_12) (LA stopl7_13 stopl7_14)))) (LA (LA (LA stopl7_15 (LA stopl7_16 stopl7_17)) (LA (LA stopl7_18 stopl7_19) (LA stopl7_20 stopl7_21))) (LA (LA (LA stopl7_22 stopl7_23) (LA stopl7_24 stopl7_25)) (LA (LA stopl7_26 stopl7_27) (LA stopl7_28 stopl7_29))))) (LA (LA (LA (LA stopl7_30 (LA stopl7_31 stopl7_32)) (LA (LA stopl7_33 stopl7_34) (LA stopl7_35 stopl7_36))) (LA (LA (LA stopl7_37 stopl7_38) (LA stopl7_39 stopl7_40)) (LA (LA stopl7_41 stopl7_42) (LA stopl7_43 stopl7_44)))) (LA (LA (LA (LA stopl7_45 stopl7_46) (LA stopl7_47 stopl7_48)) (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 stopl7_52))) (LA (LA (LA stopl7_53 stopl7_54) (LA stopl7_55 stopl7_56)) (LA (LA stopl7_57 stopl7_58) (LA stopl7_59 stopl7_60))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2908=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 354 354 2908 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2908) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 48 [0x1fc02b103f829c0103f803e207f04880207f002c40fe10f005f54005f002028ff004231fe480103fd800207fd6205f848902fcb102fc43c017e4ba00bfa800bf,0x2517c40517e21e3f8020a0fe9c0081fc0087c3f833c0103f8010147f002118fe240081fcc00103f80100993f8010c87f200040fe0040234fea40081fc456008,0x28b0fefc00a1fc45650bf2958bf0a7285f947c5f848942fca162ec00b197e03016e18e00b70c7005f800812f4004097e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 990 357 [0x8c4f894e57c440e4dc43d642fe5026181db285346245b50508c4808811bf03622a96a31c42107121f350d8711fd2a2c9c620b40ed91df2e218b20ba0a07649b,0xc2d4282e3a0cb960b96d29df2ef3b6444650845b4d85f47b6946274118925a86d5a5f2df42bf512108470fc91099c51af010b452490423246331c41c45fa969b,0xad4afb614ca911df94c5c57da5bf4a64c94ba81fb2826be29a108676965181f3a267a622b27fc8210ce0aa5b4228d263b2e8a14c19281554f4d968a587acaa96,0xcc47a4553c05230a2e3a188299d22e06e071196e5cdd0a0ce984ed5024b66f1132d7cf61a2f266cb3d268ae693f92d2d86f282e8334242a3e852666495ced454,0x4b5f2d9e946f82e064261412ab69ca6bc81ccd3590d795edb1be4332d2a105ea088419d2c67385b0302514d5908c479b82e5a87649432c3464dc1728299d0617,0xa240ce5b0a72c8b81e5af872485108818fbce1412c2dda2111e66449606f4d7e13b4d12ccb66ce22cdbebfc96fdaf9bd27b0c29996d6fa54f057b6cdd917a85b,0x240412d96d1de944a55108133c6f96ad66c106a3a6a64b3b7ef3b3aecd1293d2be541fb483ca16c110901295fb4cea949644510f9c4b056fa515b0675199ff2a,0xd6265225f3697d22b26f4b3fc70d36367d85889c94131c1045311290e5a91dd0281e18e8462438508cb4232d1d0a0aa0d42d4973d116f2d2cde52c128c0f1739,0xd08cc8369ee6f1489114490fb79688e5bc0f28709d11f48be1196d4f72cb37965a2f276b467b00cff040f0e33d41b4501e09e9688b11bcbf6162692150691d94,0x881fd2ba1d89ffbcb8794230445f4e15cc38369bfdd2b78ef12093dc3784f14ca451e21e547e5de0a5ca5f669d086b42854a42d2a613ecaa2c9513bb43ac416c,0x8546613412cc4a5c8869c3199cf21ccd09f065c329b0a205165d21a70b675f0d66bd94d9460cbda5f]) (by decide+kernel)
def stopd8_1:=stops 48 [0x204bd281025f94945f0028a0ff9c00a1fe00a7c3fc33c0143fc014147f802918ff2400a1fec00143fc014447fae0050ff005071ff200143fc014087dba0050fe,0xf28a8bf5c50bf3450bf2838bf28d0bf9050bf1850bf2810bb28b0be1050beb01285f8b18fe5058cbf1bd285fb638fe53016e53017e18e3b863942dc31ca17e50,0x51417f38a17e53e17e19e50bf2828bf2918bf2450bf6050bf2898bfe050bf2888b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 1058 429 [0x6e72192036584cf837192c90be6999f073b036f8073717ccf8a5c1c4c0e1e0707037f815341e12837d83998f43030241cbc7383958380e4e434e0363bbe1437,0x82fd27501d8d683af81bdc17c17426c4da4b6a2f6183ad8da1720eae006f303a995a5fb4d1c92d074f037782f820b837581b3c67c074b03a3ade0e86073f1bb4,0xe0c0839e41dfd6a6b3ee0836b9d346ed077b5417fb0cda30241ddc84f75fc1dccadf59c1b4ca1310be0b9ee5a0281dbc1e0ed617b83b395a5f94d339070b037d,0x22b36e0f4619e27e30322b1dc1e5c22b216d4472de00f3e03c1e6c04e8472401e5c1196d4b47780f260e03c7819341cf32e3bc3fc0dfee0f16078708a303c5c1,0xc83cbad37fb83df81eec247241edc1e0f664ca41ebc89dda5ac07972132906d3dcde26d2226521f6f2d13f010d28cb4f727108ac823788e0f5601e7c4f0f07a7,0x54bbc13694b44d3826b4284f642d10fa5b571dc344ee448437a07db03eb83c1f4c994db83e784164760f9635899483c7ad37f707c703e184ca411c907b70788a,0xfac9fc83f9e8227f2215da51832e8bf2d4ae87627fef2e18f07e7020894c87b81e0fc614584ab80f960e0da6ff703c11de5a26d206ff709e28e48a3c43c1f7c8,0x5d90783063bede3f884c2414ba13690813236101e4c250fe84da41f3c0f5e07a3213e0db6b745a1016778208070040181ffd501fec0fee37136907f32383f781,0x58470e748f4da51c9082707f883f78b477cba6065588e4a15ec1a86969ba9ee04118207c103608172080f5407eb0464b83f181f7c0fa607b303d381e6c81e4c9,0x92102607f3138ed9e2b60651c934079f20f20dc627e7cdfee91e9b4a39292c92df52da8877a92e106e0ff04210ee1eaa5bd13884198082f3b83db81b7c67d041,0xd369de08f1094c87a6d21ee8de4f48e4a1922b7bbc27d4b536929d6890481f5cad03d5b5a7b20dce33f51041f83fc14ba04429521c551581b083b239223ab7a5,0x5525c1fdc5fa5743b49f8fbcbd4b7a29d689147907db0375873e6ff7085b042b8b784298213c09b49bc07e733735358ad4ba6d2042591c90211c4f084307ffb2,0x3ff913884358219d52d3583dd81bcc0f0e44fee239280fb7840b90ed08e4a2d410c606ef02f501fec3f825743b13ff72e226d223928085f097f12d36903fa0e2,0x16a1d8465b810760823040184b583df81bec0f162741f6f2d35843d81081f21db3c47241bdc0b8c621b477d44da49c3fc21dc10e62de10de03c20ac10361de08,0x621d8460a0fb7a1085ee02aa23924e2111e2de07a5fc7f044da4222d504b41fc12b8d4d6954b70270807260645208cb758c274725541088716f088301e010fe1,0x3885]) (by decide+kernel)
def stopd8_2:=stops 48 [0xfac58bf0158b1fe5870cbf0a72c5f853802c7f854962fdf162fc03e2c7f961c12fc244b17e12200b1fe21258bf2fd005f803712fc021797e6d600bf0058304fe,0x2c28ff005a31fe480163fd8002c7f802c88ff5c00b1fe00b0e3fe4002c7f820058fb0059c1fce80163f8016587f080058fe0c00b1f5f80163f8b25397e45658b,0x17e962fcb2a297ea8658bf3711fcb1b897e86258bf2c85e5f9b5962fcb2a097e58304bf005941ff380163fc016f87f867802c7f80]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 909 360 [0x408a74467b00c394f12d3d670228c035043ffd8c61ba3a4e9e9688318c37473d1d23e19ec4f4b4c7107f8830a4089f544064226c112e28c0f9c224c144164ef9,0x968205c3b66d4183ed5a1db208b4630dc422edec8f86238684845b841a4108b3004578178c4e0828c292f9ecb4225c830ed940bc602f968784558dd23cf8930a,0xe245ac4554b7d869f04521f636822d497f08d3247f66e35108308cf1853eced908cb04638230d693fba479f12045f830a4ed9f683480da3b679ad1852044f87d,0xc4ebcf68179c19d7223ecb43165092311b9f1204758c290239c7ba811c6b4f70dc27a30a408df21478fb3164236c9f09e11ae03e26d29d2393164423c228c7b3,0x42c9ff6084cac65ba479f128c293dd409075a211890120608c41b8afe5b38ce7b7f611fe08fb047b823cc0bce45ffb847783fd241a44fa29c5e6bcf65a113647,0x2c5a184a38250c127e093b049b824cc125e092b7384938248c123e091b08bf8479822bc27ed40a1097a518835eed3fc0245c1226a88470243c9fe729ea095f02,0x47846389e11563ae41b6d6f6d7e53aad2090f3684fafc258c841a4257c04ad834f84ab8254c2129e13e20d26e047b907c48118645a208d704620406507d48825,0xe3099f03039e52091b04b9806df7b0333f2e22d3708ff046d8232c11660f0e067f8211f609ca30355f9ce2ff6a079984b781096b0227c259c7186fce6ebf0f89,0x81d44131614fa095304978261d501bcdec0c44e424ac6149684c181bbc082e124e478375873e12fe097b06906909770fbf61a7ed0923206e718f221cf848f806,0x9fb5e661286099b240bffbfb0367133a424fc879caf9ee0602810997012760993087dea07ce13b212ae0937046781bec37d084131e0fd849981bdc0ba14f87c4,0x210a132228c290268c7b3b643743ac30a409a320ed915ba13e24022fc7b00c3884c8849c95f11069b710f890c290d30c3c24251c7b94e1b5293e2099f07efd86,0x809b3088d69080ce3c409e8c604d98232dc23bcbda0d21f13ce135e426523cf8930a504d584fa1326b48269c0614fb10190e210134ea8193845b84f873c86148,0x122a909909bf54f61f1262c86e04df91e0b5ab0c59b7e74614a08df084137613e1f3fb93c30a7da7c26dc1f1284cd50]) (by decide+kernel)
def stopd8_3:=stops 48 [0x62ff8162fcb222fcb2a2fd7162fcd162fcb0e2fcb342fe4162fc6162fc1162ecb2c2f8b04497e20b17c20b17e582ecbfc458bf0c58bb2d60a5fd81962fcbf47f,0x9587f00109807f7e002127f084d62fc244424b70160e5f805472fc00f997a007ccbf001625f16505fce2c5f96f85f867962fcb0a2fcb462fc9162fd8162fcb2,0x4888007f04880807f04886007f048fe007f00109507fce002127f80109447fae002127fba002127f001]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 1032 624 [0xf9fb0b094902c888f8606518281411968a3a1168f293cb50c99b6bf04104ca0c552d4fa0112de4606c33e70afc4386fec1148224428722fe919eedc31e0d410d,0x9f046e27189429352d04502ea16241b250b06ca2966f5fa396212f4481a420f9156c112840441884622d08cafca23af709c9b88aa40f3504110608b4630dd1c8,0xd9ab53e13f9c56a639473c7a64345edf29a9ee59651914c9bcb2c10e227531308c3616d2a4b19eea1fe1872bf215928581a514afd109497cc6dccc9816444292,0x71db3c5733cbdb30149b73094c6339f2ffdd23e2397b6429184aa96908c881089c4813e223fec412d48be4270ff3d940cd994511c0523e1f97a66d327987b31c,0xa4ff65dceda89f89643dd7393d3df2fa4940c5194a7c27dfccb6249487329e4f97ce44383aede6dcc65267c63079d08089f17b2bdb223a08c67932d9c2528732,0x4e9db3c5fd23e2b94fac885acedebf1142a9ee2fe50e675f882ff9d276022b7a91c4a29e559382517fee52c3fc8d6514e187fd4479913c8acd63a13ce215f090,0x24e50ff5ee3f9420d6bf63f724f343b13924a31144fd48c249ca47b253df2611cd3e53b9a27129eca066fca27f71f5947b8e67d343b101a3d9c121ccc442ffcf,0x32dd7b92650834bd80aa902c9389492257b5fcafca473250e152b882d60216e09732753dc8a553dd6309e0195517f2c90e4a7ba8502a1dd4f7393279a1cea1c9,0x9c4105f0115a280f04f4b4408a5a06e26b0be352d98cf6088b44f86119685f15410417ea4b8874b4b37a18c10d0c63df217fd9ac84939e5b2c7b66d2f8710ac2,0x45010a869fbe6f49ca2364521a775a474c065c329b08c114869dbe9065790d9430a08b2f554e2e14d8782a8216d3d01f51020137a131c2faf605872d11c0fa89,0xf6239325a08f449409cb79eca1c14221184a4d4b409c5e6955f2d2f58f268dda14ccd417fb0c577caade7bb12ab7d675a9ebcfc7f6517cb5f46ed5ac47f26a14,0x114d7951c9ae4f4b043196890a04]) (by decide+kernel)
def stopd8_4:=stops 48 [0xc247116e12200bf008365fa99802fc24400a3dc2458003dd4f4017e12223e00ff09100d0f70911800f70910010ff0910400ff09100e0fe7412200fe09100b0fe,0xe3fc2a5f17e4ee00bf008525f8578fe3023fba003827f00583827f00803827f7e003827f3e1c12dd53c017f61200bf0af005e857802fc604017c12230b71951f,0xb803e3fcd007c7f807cd0f700f821fe0803e3fc03e707f3a00f8fe00f961fc2003e3f803e807f0600f8fefc01f1fc45601f1ff59f17e02b3e3fc29c03]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 850 710 [0xc41282304a0a9a2d9742ac1f6082f9b41c271f12133517b1ef991e5065f2d51f0c9c9c715e1bc232d08c110b67b8e51ee904368a3df2d0410d88f2c96823db25,0x15314d9053659ebd74d6518c53643894d9aa15314e9c70bea7488f65b51544a7c85f4a7c84622d38c2704404e4888e248c64030552d2f878731d05fa8847ba96,0x564a14aba9a74af4840845a73d5412ac93a51a7ba96e3813a3946078b96cb1d06a20db559a2a86f0508102fac70d0da2d2fd44088874516a118c10c7417c232d,0xcb951cf0f048426f4b3fc7f6082647c93e437997ed08c111e8706a55016a5b511ce7a881027124f8465a02211214b3fc78e24f61ce7813d21b69bd2cff1d4713,0xa1455e4154eeb388a95691d74984b32505c4d62452492c4826e90d383510e864b120807101406f3c53465a150204159e8e79b18c97473cd946325d1cff6518c2,0xe0f97da6649f6de5a50288b516afaa1171ef8cfb4de1ea2906c8812a3a57eba7a1025af20c95064955f68d4d795f6915ba981268f62af1d89682214f40ebc880,0x8c242f7c579515fb024405a499f9aedf6d9c9a35f1748087ed19222bd73ed54115e5388cd12094b4175795f8957fb2ccb3df28af457c9c4708c27db324fb6d23,0x130650a9e2435794e7ef96d410129d9c4188232d5780a2852fbeb9ebe1b2c438aa24538237579532326cb1e4b5175295c8d55385f35054825a52be5579650125,0xa5f57da8d6503d9a0fb55f9feb0f4257a39352e967e83638e5fb564becb4dd42f8793cd47d339418957d07b74be5171]) (by decide+kernel)
def stopd8_5:=stops 48 [0x39e009f0158bfb0b005f8043d2fc004297a00214bf002065f007ca0ff9c01f1fe01f0a3dc03e0993fc03ec87fa000f8ff00f931ffc003e3fc03e447f807ca8ff,0x497c1525aa4f8e785493f587f43d1fc2147f0a90852f42a4214bf1031fc2a440cbe0015238ff74002a4fe00152b0fe0015300fefc002a4fe0a9ac5785385495e,0x5380087f85382007f85380707f3a0a7007f78005f05388007705380807f05386007f053fe007f0548e2fc605497e15210bf041525f854c02f8305]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 742 760 [0x92ffb42d7685f2f7ea8c71e757da31828a198e25f2daaf28c452f955f6d4a464d785f2881ead5788ab55e6f0f50eec9acd78a2f96be8a773d61e25f2da2057a,0x1d292d486da899ac52bed0b8a6a0bca5f44e8a928aef955aaf1d650bece8b14cd3d4fd329997ccc674349cccf66c0ca1cc76cf35e7e66c93d3e91aaa5819a72e,0x6204a71d81a921cb43d071080440d8f25a211c740f0c744112519682154552d03710222d13e2a968ea12010a11891ec4b4abe4153c388e0825b9cff9ea5eb25b,0x502d4e728dfab6091af011bf2d88a7970a6c76a08df96c453f386ca90aa229b6fd5b0a2c79a66bf1d026e90a39bcd785cffd9bd42ebc1b6a238a453973ff61cb,0xc3914c232a390da7af5086fce72af44a8a43417a2dabe3c6fc58f104135f539ca0821a208ca86438846bc4217d4b4c13102a96837e18f0a37e2e9abe53266940,0x891a7a424b929c9b24128c56cf120940b12cd1291695144af6455e3b0429e821591063d1af21595cfc7a76242b22043441335cae24104dea22a390c2311ae6f2,0x7738e1ba5b3d34250e8bca735f53581db2083685d7a28c55d4a110bf5e5c7295c487535e0daa7c947b55051ca7a52d26e92a2d86e13e4c98ce45e28f9327d967,0x227c3b4d1e5df2b24d45ec67894789b1b69d0678c850938e5fa0d9c3784623d2da822f0f4b2d0bc51bce92086c4aaa5a8a315]) (by decide+kernel)
def stopd8_6:=stops 48 [0x70cfefc0070cfeac3865791f802dc74c016e3a600bfb0d005f8f7802f47bc017e1fe00be0a91fc013d97e6a600bf0a7a400ff0a73400ef0a70038ff0a71800ff,0x21fe080563fc056707f3a0158fe1002b1dc200563f8056807f060158fefc02b1fc48200bf005a25f84d80ac7f80acb0fe015897cfe003870cff740070cfe0100,0x2b0e2fc6562feb042fc1562feb04495e22b15f5a017c1ab17c5a23f84dd62fc4747f015951de680563bc0561c7f8c0158ff0158]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 864 800 [0xc8cfd28f74d79e96b266eaa6b47548844fd201946075359680655816bd16cba359ed1af36195e8124578655ab89285730ca70065194ef22cfc4dba5b4443f5a,0x185b5154d796d4108c437ece8d7d4b4563106518aca9c7f65b3d0cb3165496ec81d5253dbaf04df8a2d82032bc1468651ae4e63432cf41ee969aebe611828bf8,0x38129cd7882f81d120836e38138239bc1032dc3ec330c6bc32fc065d99e538aa6b03a64396a4774032dc07863a1025ac232d48ce735e23d2d3d9baa9ac6a213e,0xcc306e20e20d819964065f80ea067190c6066f80331c80cbb1ec0cdb2108408e6f10335d9ffbb416746bc1a86330cd35b8e09b8a11378217fd8667810ccb066,0x18c48ee969ed411168619f64081e370cd73284811cd794ece8ae6433dc19e62d1420208219de676b246b9935f6970c866b842f865b8b2a40ceb04606738333c8,0xb8382ae19670e69a96a56cf412a592d252910d1315ccd51681a1e0d0b540d07170c892383a73c0f0d030867f8f4b534338e3535e4ab3233939b4323188dc0e79,0x6170c881123a19cdc34bd9f8695847865c3272c80d3eee619fe0cfb08b6a6bc2304349c095cca420b38d4d7968bd88b6a229c41a462b990d1f068d8b8647d868,0x9564340c2b109c736e81a2e11eaf48752c88a55cc9af0ed038e51eb109a064dba1bea1c936d3c2fc3042315c325a210d43069f8ae6436069d834dc8b4034cc8b,0xd53d42b9b86a581a8877a4cfaf421c5519c10443a12e47cef69f66bd57334e5a6c46bc351c1f5428b59c42036119af0d2f066b8457ce72aa6bc0d2b5a078b3f1,0xe573207820453c956434aae7872b990d4f2d7f70d4b0680a17d3a10712d795cc87828a71795cca1f72a9de14f2d154b4d665c334f0d5754f410cf70c86a98353,0x2040829e841c4b5]) (by decide+kernel)
def stopd8_7:=stops 48 [0x3f845c017c36a00bee83f00e85f001c94e7fd8b802fec54017f62600bf159005f588802fc058797e6da00bf22b0038ff22b1000fe22b0c00feaca8af3558af,0xc16b0c00fe0c0151feb83003fc3001c7f8c0c00ff0c0021f603d17e20a00bf16b005efe0028fefc0231fc4bf003f987e007f7e0190fe41f801fdf800469fd4bf,0xc01a1fd203003f8606007f060010fa3370c00fe01e8be0c03d1fc2361801fc14a00be0c004e4fe1050c00fe0c00204fc0c00204fe16b0c00f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 924 854 [0xd2ba4ed3f117905fe5cef895e1eac728cb68b4645e5a06ece8232d8bf94f44b65a6e0a2fd14fe75ff1e73aa8aed93da58e299261b495c388b4bafc79af2ec90d,0xbf15b12ba4ec6a2fe17e0da2b188328c551ce3fb0b60d4571da2f36fb510088b4b690204084b8710ec38b9d0845a7ace6e968d34e17c2e6f2217e0fe02619696,0x9cccee6a33919c9ce9664149072484941250c95728e493eca6664459cccb2cdfb45e4beabdd951c8846088b61c1a95552dc71d41f5050a43b28cb6e303f6118a,0x5c09c172dc4cf6616085014534ea3d6f998b309d931a53696d25d6661cd0908f5163a8dc161cc17426b226f21d3d25968a5a2af4a59659743495d2cb452c2ba0,0x1968274d229a7133d9b3d37c3ca0be267b3451d28c42270aa9814cb24a5b299bcc102e2a4ce66555a6773452e4928c4118ce0a998d4969693399821699dcca30,0x17c53111691dc1e4396819cf08cb4a7e51794eda1271893e16f1e090f12c892a49010ff3710069f13c62105ace8dba227d9a85b523ba0794398e1412cc66a5a1,0x6bddbc2da1c272de7b2c38847196938465a812a4168848bf13d122de7b2708cb520486def185fd4282b6ae9153a2b361481e503a968812a7a96a456476e7915e,0xb44141d298ec94b78c408adc6a4bf5eedf52d0272de7b288c66410828465b4f1168cde72594339b961c973f28989498a4991c8208876d0455128a1c55105a5f9,0xc0dd7f9d9dccc859232430240d386434f87fd4f4cf64b6f154f40dc38969f285515abf974f14527390ca102fcb3a44a4f2e3f23397e8b324bc94b1f911a96d9c,0x2108108113a287fa2d2d4f604f52de08845acd23a8a2388bce4523edb9b0a4a1fe6a6633362a96945ce08461beef192cb0b2c94e9321995cc2d9db]) (by decide+kernel)
def stopd8_8:=stops 48 [0x5f11a802f8300507f4e0c00fe0c03e1fc19e1801fc1800a3f83008c7f120c00fe601801fc180263fb806007f060088fe0c0151fcb83003f8d06007f060038fe,0xbf17d005e8013b2fc015f97ed9200bd010051fc020463f8900807f300100fe010111fc0202a3f9700807f1a0100fe010071fc020343fa400807f0c0100fe0f50,0x2000689fc2000429f82000429fc1de2001f81de2001fc2000a3bc9080077880038ff182001fe60013e1fa00bf001a25f877802f4714017e4ae00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 1025 583 [0x352d5e269c1042a4eb4d21ce741d9e0ff43388b43b2c84719ec3b1c95e8e36f71a7be1cf60e4f2bd21c6e578e93c7e1513dd7167db691ebb4abb29c592df52d,0x3510ce221b9282bdb61de60eef0465bc3bac1dce121789a711e06a9823f2109e75e240ee32bf2076f843b6c1fe5a076b811efb2dae7278abf22f69e456f10ed3,0xed91348b0ca3ddbc3a2c3395f10b0ca2d41e06295f3d17f19c7517e8a79afce22f322c1280eff097f104b40efb2b7ed4401dee17f56c4104742fca783cebfc11,0xc8420b8b146f93af76f2d0f2302f16390e9314e209ca57c6312b43c7d517b911c3fc3c6c1e2e2de1e263d875983a3c4e1e1e04394c0821e160f0754b4a3eb289,0xece86da443d0c1e7e05696c0a936b2bf874f867111f94afd441e760ff18c27b6238bf879b8f43ccc5bc3cbc7b0e9b13821e560f2702b51460a403b1c1d2e0395,0xa07ab831d9928cf684347c18ee05c2c1d6bb33e88f43a9c83a0c2115385207a985fd7bb796ea5a01e9e015516792703d2c86debd875197f0f470815a2839fc17,0xd3ab33ce47e8d027821ec63d8e9cf0f731b10f6f07b58508847f21ece41ec61f50f1ca42750fa228348c063d905c787aa4346c063f920f5f07ad8a311e8068da,0xe96f33e84242048aa1bf0f831b0f7f2b3267e3df24ea3f10f6716f4f7c867d5e90d3ab32e848af040848de3d4e7d4f43dec0827b5515e099f41eee33f10a51fc,0x7720fab07d383e8c5a1387cf8f43dac3f921eb642a885666a082e7b0e099f103e6c1f2e29c7be484240355c7181f26407c78f60aa7a1f1649b0947b11c10f871,0x2d1070505f0416b3d07ba7a25aed045a33c2313d52e9e8947eda96807bf80b93007b790df0f5f33d0f7cfb0fbb0accd440b94621f43edc087d987be43ebc7b0f,0xe11e1cc65b102538ec0276c1cb4471d03c3f0c1c103efc5196a2d18c37a893c735154b50731c47a1c6712110e64d4b4a303a88f409d0f148465a085d57804eb8,0x59d3e735154f40fe33af21fae3d18c0fcf0081fbea8d7c87ed95e1f9608c482d107eba3f939e0369bc3f1c5f0fc30235880fd307e790a47436ca70fcb67e1f8,0xffb07fb916f4620ff354b5211e21fde08c09e35a0a0c10fcc82a96a10082181fd60fe71c6209df5a805f990fdb248c41fa6]) (by decide+kernel)
def stopd8_9:=stops 48 [0x31fdc04003f8400447f1a1000fe100071fc200343fa408007f0c1000fe100021fc084003f8400d06f18004f181000de302001fc2000f19fc1fa2001fc00344be,0x1127f94b802fc88c017ed9600bd1000be100141fc2007c3f833c4003f84001477080028fe242001dcc04003f84000993f9008007f080011a7f521000fe1001,0x2000b0fe00b0234fea40161fc016223f8d00587f005838fe00b1a1fd2002c3f8600587f005810fe040161fc1f600be15b005f001411277801c1127f8c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 1202 1023 [0x689b573d25108088382511e8846f506d2d4d4e4a082d04f4d7946213d35e513af9296082d10088b39492a041142828117a123528e1d4b74e1e96a13b51ad90a2,0xcd46626a2447272974736fa82968a845a2a289659625e52432a75194b655191c09ca26df4040b0b48e846e53973f2821fa89c26433322923992cca6651327223,0xb2b44b5f3184887b6d4174beee4a6627c74517c88f2ff3742539b9ca0c40fa3259dcc894e6e339f88f27986c74b4a6e0b57209dc481f0cb04453973f288f0d24,0x14f6a4d66118a5c98e6f920556fa8a83d893398461620bc24eef3cfa9eaca3fa214012cb5e2834782a532d9f7cf666d26cd6664d48eaa969448029c70c885cee,0xb3a420ee62051af1059d16119ef488d78229ce66ce118e882335e5efd2208e2433379f7d2e6af6799432200931d3289cb6f31c482f727d10a00965af1df64031,0x383bccf864f3e4f624a304335e20cc6331d1617e290c4535f50ee66e257c5510833d3e193da92d823d06ea63b96741888b4a7a81418bdf666a5b1217837531dc,0x6733a8873db657e609438f73a8564d448a767a2ebd2e2641bf97ae490279d91228aa1fcea25c44d455116c11e846639462f7e7e69a96ea086aa247417e593f9b,0xa98e0cecf4af4f232c1c838d2f948c8f3e6c98ece6bcba9ea17972c0485d650e6bea7268b308c56e4c70bf54969aca224c1420253b3f5e72613cf8b92f993cce,0xf90b56bd08b6b1897a02f39792d8463973264b394d7ac6004990253f392cb622ea5a1c42a8816791cc2d99c8c9ccc9e7b3439d44b9efb2d337b9bfce1e750b29,0x5944332d410be099fb49462e9650da6b04e6243823a0795033a1025aea5a08467cd3511f8c8220895552da969c9822023eebc33fe5e44f3a404f7e4fd64f413d,0xb725a0a13a8f51c44adb2880250a0290fdb90a8a8e8e4bc6e4be8dbd04ba58fdc9515e3174138b49b1112944e79c9502565962647e27169b7d04c05080825afd,0xced4a5d44a2673ca6c9ffa4a00bb04b536e6c44c33ae9afd094e6f9283620fd253e13e5d2004b53adf24020c27d005d9da9b7043f863bca6c484a09c5c95160f,0xe9bf4118e9b2f012cfcfcfe249e014e77265d90058cc9d4eca55e90d3f01214fde4579464ba361e9410436aa2bc13b09eda44cfc0d93f9e0025877e90a4f0024,0xa82837ffc828b4038c515a67f3200b98019711cc38817259b3c2a0bfe486ca5188138392d272be433aad780d4ed6442ca73f990041c1c52e8d78094]) (by decide+kernel)
def stopd8_10:=stops 48 [0x87f3a4000fe7400234fe754801fce80223f9d00547f3a5c00fe746801fce800e3f9d00687f3a9000fe743001fce80043f9d02007f001192f802c147f3000b0fe,0x83f802a707f2e00e0fe3401c1fc007383f8034707f4800e0fe1801c1fc002383f8100707f075802f9d00147f3a0118fe744801fce98003f8e002e8e002f9d00c,0x100b47f801f12fc35c017e1ae0801fe0804a3f85fc1003f800a707f008ce0fe2401c1fcc00383f8064707f2000e0fe0011ae0fea401c1fc0113]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 900 1111 [0x644a311467753ce0854a1729aca8f2b54ad72c8cb3f2ff4d1d22046bd510c9a86c46acffc9bfa0231616c90339a1be567a37f74a569ac469c85511bb4d412be5,0x7c7a521b1eea502bc11db023ae11d324ea0e73a11cf1cf434fdfe725c32e911cb2467a520839c370c724471c7388e181fc4a73be8de5c11bf08dd846dc2366f6,0xe8f4482d8e240e1203538bc9e1bfa521b1eea4047fc1c111fb0df96c25c47dc08f9847bc23d64af423d2911dd4821a7ef81b808f3823108f18f6a7396cf71c47,0x7891f8ff2442123b0bf96c04437e949b8246e18c1048cc6c122f7a526e09158a30dd0913aa0a3ba9553d290041cad82446121f08486c1188485c7a2426120f1c,0x12532fe249ea367d01247091f848dc224560124b091d8f438240611eb2e711cb0a11c7084752a89a4ad3287f64a365ff90d7f0491c1c3712431e9cb48bf9c62a,0x4c251e128b094384a0c24fe127b093b849cc24de1227090d8481c23fe11ef08f38477c23a6126b09338498c24be125b092b842651e94ce54695a2585964259e9,0x1e949b12b72129723d7cef88dd84acc7a718812af09558e1271c4a4c00ab84a9c7a5225460d88eb811b72129f16827a5b04a3c222bf5108d9bbe2129b094b84a,0x21c41c58e48063f880a012bb0955857b33ea12bf091d90211090e888fb811db0aa0a422526522864a6322cd21b82576471d284a6c2df11f308df96793d6796d,0xa3289c15e99e9d0608633beaf015539d0884633cb4f50821bd5457870444258629e2e7e796d33d3d577f9cb425f9e35173b3c2fcafc3a9e8ce5d2b9c4cf4ebbe,0xc40de008384b5c25a6a7a0cbf29c19c38020ef464409e96c4b3d8e096599fce844382f2d3d58e5fa0c43794e339e968bc43d19a94fe7107116833b7e258e29e7,0x912e706f12c333c4b8c5a7b538490e08a462efd3cb6a0804982331d1bfd190c382f2d3d414f41bfd1928cff24b4fce435fc230412df1bc12db7a3218460a88c0,0x7cbe097980c5dd0918c175cdc83a328114b863bfe0938c402e8b41d290cdf6412c70b2c84e8f464de25de38e908c14bbed194f0e0bcb4f570927b8e4e25d63d1,0x685cd73e439ebc8725d1d04878845a7a85d03c467f1ea2bc15affac926]) (by decide+kernel)
def stopd8_11:=stops 48 [0x1fec00043fc444017e45a00bf427005f8200a0ff9c0801fe0807c3fc33c1003fc100147f820118ff240801fec01003fc004397e0800439fe1ca0801fe19600bf,0xc600507fce1800ff243001ee300643fd00c007f8c0088fd343001fa002f4bf001165f80685f8008a0ff9c0021fe0027c3fc33c0043fc004147f800918ff24002,0xd9a3fb66802fc0348c7b9200d0f7217005f802612fc4c4017e30201a1fc77601a1fc95200bf900051ef218003dca54017e2263f801132f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 838 650 [0xc4c0c2e529d066c39ec5d04bfc8d821463ae44bec0652f820b814407884ce39f1407827b52d1099f28d39b0c4bdd3c49b0f3e2141e89a7f3825a0b382204f403,0xe7d8e88e993dd1e4fb22f361d4f62262e133d39b154e4ea9f44c4c833dc17f2f82e7b9396d9e88fa0dd0f130f212f9d7284c2c07ee5f10a71d923fe5a8260e0,0x7cafa0d3f51544e8a7c310ab074784c6d50899f6917c8ea43a2d1f048a943124853c04b4f419d08154bffd8e827a5a18e2108147927b1d0413d1021d0e04bf03,0x6453e8110fdfb13e1acb21d461327241afef51738beb21d3e5efce57c8f8180a41881d361323087dea2e71c4910af074ba3c908796fa1084c7c1fb0e9304449,0x81a885606c40f10085b90df671581e17c46fb3885f03c13da968aa08bf83abc06ea3fd617c4434c4621d79f67b52d0d0caa050208de3825a7b50be1d4e1f7e78,0xae0f77075988ee67092f8ed09a184cfcf3c825216517e3a979a50866b04133b1b0e099b8be26660f7475e09978d87258335d40ea9e2e529d1132b5441c46bcde,0x15e20c1d134b4fd2157e3585f135f4d9202f5dfa8f3cfb135b3a09ab90face8d89a9bbe15761134f01e2ed09a59099b99e0e88e268e0404b0c23ae10bb3cf21f,0x5fc712149136315f98c2702802622d00d026e684e4114086183aec3aaf463a213904dbc26d6457f25d136709b187f2410bf075b8744c7a8fe4b4cd18523a253a,0x23163a137b07ffb108b4f563043b0c7a5a138885913e22d00caa0e2c711ed40f2a838b1c45b503ca31083823b540863841c71137309b3846bc6f89bb889e6a09,0x204211d420421084744204af85f0426ee42220433c84cf138309bf947b2e85f43a1c444f227a5a810c722c90bd715fa888be4]) (by decide+kernel)
def stopd8_12:=stops 48 [0x200bf5d4801fed9e3f806cf2fc98c017e00314bf340040cfe24b3400fe003941ff3800e3fc00e147b801c1327f801d90ff400071fe6800e3f43cc017e19a00bf,0x4017f60017e78e00bf00da25f84f802ff852007fec005bd0005bd0005f894802fc7f47f1fd005fd200a8ff083005bea005bea005f85c802fcd002fc021c97e20,0x107005e8838008d3f441c00469ff6363fa228fe88a00bf9d4801fe00514bf0056e5fd8c802fe9004c7f8d8802fcf2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 990 659 [0xcb813932bca3109c784e2ceabc393c09af1d13870729e19564715abdd03d54420434c8759c4194658eac329c3a1094894e17c438230e1d3713585f4510884643,0x5e9ae509d58759d09d384e8c2736138f2104b1c23e6118b089f8436c21ae0fdb07bf83b1c0899e05442c838e85bf5358268e2f89cf85511df18c142736042f89,0x223f9c7a8afa9691fcd40ecf07085903710222d13e210907133a1bf37514b8a2d04d8b7e274e19c27be0aa0bc4f0c5f13a34272277e744eecaf13b777c4ecc27,0xd1bf6742046bc0da108146b0bdf2133c74b4d617b61f4935e8bf3ac8e9af3d2d1d375535a28843e72019460753588670410475084082ceaa3a248ead49afa81e,0x20f1af10f8f076f89e37ca7678ebc04f1cb597d8424878df11a8840f10dfc7a8af4202f8c6b03c6fa46739af0edb1e969ecdd6bc5ac110b227c4018a9f548f12,0x81040c03b9c2175998f23a0b597ea0602b5e5f378828be089678484c6bf1c3e4c087718389c4592538bcd785f2d497a7d90921e315ce3d448e8389be3ce25961,0xf97077784744cf31c4f4c279e23390aef15d6641c98f23a954132b0e89e96a1dc7105f392f7205f588ca42bbc3b3188f2d3d370288a7116862109e5803bac3a,0xce9214103f8bfcb846064e2760ce0a112a84b5c244611193087183e6c1de61d0be86786a47c64aeb320e4c79417dd0112132b212d3090f8118f086f84f6c27ae,0x3452f18bdcf72097f03bfc22d55f8ada42ba4ec4084917f0410430111696d20408109718c43b0e2e7421169eb39ba544cd3a2fcf72081fc0ef7065a5b4af4e9d,0xa0611824e224713e3018886ba821d61199046659d07ba5a6b13df0c64b825a7b50beb184e20be019380bb0e06210706a5b2d42011cc9422078868a71ea2bea5a,0xe80ac621e395aa4030d07ad53523e88f9bd2cff1c3c15a263820c7c396a044cf073f421544188f4c7289927b98ffa211686232e05d5132944120874dd098e47e,0x11d4096d848bc233610ef221a90e1ba131c5aa5070d48]) (by decide+kernel)
def stopd8_13:=stops 48 [0xef248001de27e00bf001265fa0001267f878a0007fa0004a27f200a5007f58e8fe5c63f971802fcf2c017e00ce4bf0ad005e856802fc2b400469fa15a00234ff,0xbf001a65ede005ede005f8a8802f82dc7f0016e5f9b98fe00517e00724bf003ea5f93a802fc00ac877909802fc614017e28e00beb1f1fcf6c7f3db005fa00028,0xda63f806d3147f8738fe1ce00bf0e70028ff2cb005f8f6802fc524017d6423fa108fe84200bf240141de28200]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 1052 387 [0x9f5813e712e967f8ea966b1c865c8811be8787348261acff1d52cd639e749719a74e9972021e612969ecb88ac8f9ec06a1a5a6c4029188768e6018651cd3a11f,0xd0474b5540ea1c128beb1ca13a23463d2d0dff1baa88cc8460611884020b8c61ba3827e60f1d2d013ef0608104146f4b3f54b3425be123308cf843dc832e49e0,0xb4806a7a01e06c4ffc0a7430f03140309fd823123a0d8a0195452e459d159111731688f4875123889ff84fec27ee6710695c64402c7a23d21188420c15456823,0x138f00872b81367146a42fdc50ff01337087298134082a1740f133309e82813c71140b0a03815a8c485f98ace2716010fb02aa2332abc92f50e2945f58e7d969,0x5fd8188c091c11e5a7b2e235e06c0508a0784402538bf5e272647133b0883c9e88c48e8a0c82231216ad7a0debd145b04842f0446bc2311d0ebcb4f4deaaa068,0xf74b4d6165608c3738c5510823108f60969ed42fa0141817c3c0c0c56a8130601d3c818ac27361031396b0bff031384281e42e81e272e10311b1c40504c8b758,0x3307038a767ebc0b99098713c1d5cb34a0cc18cc5bf444220c35e5a2836c7027051d09bcd7a21a5669f61f4604a7041086901417072daa043fc81417d0df67a0,0x782220129c4404e0c09a18b99131b212fb241fbe0fab078585066229d9eaa173228561427014e6142306bcb4507c26fe133f097184a7c2206139243e9c1e0e06,0xbc999814fef604378135e27320c6e366bd4ccd669e71d7bab34a5af1063707058b4f65d54d67b046bcd820508094ecfd788d0909e196c1142f0e82200a7b0add,0xdc14e61168060882084bac254e421f660f17094ecfd7d4d3985418262c043981d6c0ea55041102a66673897384a8c3afcfc3ebc1e26278286e362866a86f678e,0x88804a717ebd17c470cb608a1d874506410be150e0b56bd63c55163c2f82235e17c0190c239af4ad3da780c86402696018ed5018ec0594ac60878d8f4109c021,0x221643243eec1e460647070b99e5bf4b4be04f0c77d0b467678466b098f03b18fe60c8e111317c4add74f1407ba09e96888222a88030e91c4b4f69e235e06c2f,0x8a11bc1f66e21678cfad068288e0e5a864a0be288635859595442059e84c7c84c0c907f184fe60595867100a1f847a22dd625de12b708d38445c]) (by decide+kernel)
def stopd8_14:=stops 48 [0x2fc994017f6463fa118fe84600bf1df005f8d3802fc00ab97a13a00bd09d005f88a8fe00454bf38d1fc00a5077ce0028ef1e1005fee005fee0028ff0e30028ff,0x4597e8a23f88b822fff0c047e90a802fc5ec017e26a00bfb251fc7fc7f1ff005f8024f2fcf002ecf002fc324017f30017c1b23f800d92fc68c7f18f005f90c80,0x1b5545f841fe2df57e2dc2e7f17edaa3fd948ff64e3f92fc30f7117185f8da8c2fff0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 995 1094 [0x18144b06fb256b208d6a3495ac82a6309c1a5911ac45a01f3d2080106e70012d51be6bc11312d3d97421ad09ec06a1a5a6c2f94510c09ceca7435b7c2a03ea6b,0x1a5914575bb67397f6759c88352fe978e49b66b29ace44a742bc41dba836d094e5eb23ec396c104bd640514c1cb44e9c15a4a4ed4592b490e6fb217c0513c09d,0xa72f391a59f6a2a90fad26df3a59fd3abce4020c852004b538af02d67222d56c44563b3da2d9b06da0e64f20835044c8c09858bfb3ace44a757fcabc517c28b6,0x116c4395a4a56c024c35a4a18cad64156b21c5fc3883fe65b069641a991168061c2ffced94f52f096965e695154ce12edb11cf06da129cbd24517fe628c6b684,0x2d146f245188506296bc04ebc3ec2315b1154d6028d6103684614ace41567223d04519c83c1d3f662012606a81548f880305ecd9696c024c913a2d88d82a8235,0x4227661134f0993844c4c2fb9d6336d20475e0a43b1f58a41851fc28f6d425a5914770a39ad83fb3aca4412152671d90979e75099c26b19aca6debc45f09e1db,0xd2cd412d00c4277637828be010642d788b537e16d6bc5acf625b360a25b5e8a317cd223eebc4edd8e26a63e690cf3a6a23d0b66bea6b068e410b6daa8804f8c2,0x13bf6389ad8526c292e0cf3a4114935613f8cdb35e852271f58a47aa08a4583ac26da3c2738c145f00830bfa03dd479d353de622d5f8c85b5af16b1a290e4552,0xa2f66cb4b601263da2d88d82a8ad06da0e79d203eb3aba4103a9e7480499e6926f9b757482786a957ca35a8f255f36d07ba5a6b14a300a27925fc500a4faa3af,0x98481de7a31d27452bc214ab0b873c10e27441fc133e3a80e9ccf8e821c476126c04740f04d7c16c1ab6508476294ea96d5b3517f01179ccb4b628044084200e,0xc3e8910a5faa3aaa08221d011547409c562976042df014b31cfc9fc48a5db1e6b0d104621023a241380a5b8052ac20d171d110452dc089d0680a5585d1cfc8a5,0x231d14c702986014bf08388114c707c5284551bf8e21102986408297e0]) (by decide+kernel)
def stopd8_15:=stops 48 [0x4bf0c1145f860c62fc906097ec0304bf53b1fecbc7ffdb8bf56b1fd5a47ffd78bf5671fecb47ffc1265fd958fff82b4bf1171457921172bd5947f5631fd5847f,0x7fcea840ff0cfa840ffa84051fe4aa103fca3c817e5f640bf208aa5f9c2902fdb5ea17e21f50bf387a85f899d42fc976a17e182a0bf9c1825f860fc2fc33c30,0xa868bfa8d0bfa830bfa81125fd4105fd40bb2fea622fea062eea142fea322faa105]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 708 890 [0xe0a698d8710709809cb434383d5041971198c87058d87107018e3065c40533c6c06a47c44b8641014cb1b113a28e8df10ba2976281410c6159c34742315c43a5,0xf2d10a6f8456728761196e20e2107113d44b5b7c533dd8aa6b0e57da32a99100a6d8384e0a6baa235846653289fdc0441040aa20e57d5c106a3a1c10e6b40810,0x1081651350d820a0108c45e1284217b80aa95f27cb6453bc86bf2d10a75aa0972495f82574246ba96e0b9396d08b5c46227110810f7408e196c8a7380538c86b,0x9d3b67fb9b42a1632e952e8cc641046521206d227a170541c2972909102a064246b45a6c14ff4ba47dbd229f632e9a890b58a7b85c132e9359b04cba453cc4e2,0xc99f0cd81e7d08d80a7f8ca66109a9543382a06084646a09974e7d225c42084a430974712e191d3647c305c10c71197488b414f754c5e4631082a1e32d90c7e6,0xb7da083179128cb65d0dbd20a8b85c15132866430360841fea83608b83aefc7e6f0918324cf866c0c398fc969b487ff7b9260d9a838fc88969b2b3983a5be307,0xe0a918481170c9b46e01c465a9021042116808fe0a8fbdd08453868dba08b6a1ba30f9111f0c151b1b1d27420bd465a238fe1c58bca38c56f279b10c63bccba4,0xc64b8a9784453d4cba40d8464b8a95900a57aa65d206c15272462a970ccba47dbd22]) (by decide+kernel)
def stopd8_16:=stops 48 [0xf867d42fea0a2fea462fc9542fd8542fea59997f66350bf28f1fea14797f5171cbf5c5a85f97d8ff50becbfa8b865fd44552fce16a17f51704bfa898bfa8a8bf,0x40ff2426640f7133201327f89990c87fa0133207fd9c902fc82de97e21e2665f92ee22dc859b97f66a40bf25d2118f7244ba40f75bb205fd4505fcea85fd4f85,0x21e08bf10f0892bc43c415e21ec8be5cb205f903692fc859e97eb7e40bf387a440ff3a11decec7f13320a0ff9c266]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 762 1356 [0x533279ac02770e9b049c456b013a99f485aca7ba47814185c8e6181bf74af4e9db3c230051d2e8028302e25f70147550feaa6b43a0cb85170a8289008063e11b,0x2fe42cf8854246b125d0ba2798606d0a017f200a0c0a68f174ef280cfb3f515c43bf3c85a9ee433423622045335d4017f2102830b8b3e228ef019f05a92e8e,0x421710028629394cf94149d114366a602aefa2513fb88355510705c7f0017f24ed3f0d8a00a0c0b893cc311ba8222d882305ea00a38b2e18ffa2411068902751,0xa82e4e2028e2c3854ae7b81418075d43604d643f96dfed9048110e0b8710846b0e5b8870a0543b01a8e9437ee0fe5faa6a21bff5c93a42b5e7d1b744148e3108,0xa9e841c55004dc06c516d49746b368b4382208154415f0e088015b082be090208c67820056d50055c5188dc136623588b4031204119f8488420045dee8dba082,0x84e00a2c099eec1021393e6082f80ab8120c63050213920ca3116be5004dc1b2d401ab0aa24240ce841c4b58df0dd23eb4b991f48c4013b85ea091f2d0d1aca,0x1ac102678df2d5acd8bc412be350065c6e845ac539881a8200cb803a81d4d65a284443a08aa3a69a1023b245045f5f36084e172c4ce8b4da5cf1026b14131be0,0x1514ba107154013701ba796e3ea5a1a00b181a8ea1408731d0026e0e3a750055d514661f9c9b8210013790705]) (by decide+kernel)
def stopd8_17:=stops 48 [0x3ffd102fc414817e10240bd081205fb22028fe644231fc499103f9832207f322190fe40c881fcc880469fd499103fad04817e42cfcbf453205f9b48fe21e30bf,0x80a3bc90820778c1040ff30409f0fd205f868902fc214817a10a40bf1c5205f92b902fc2bc817a15e40bf13b205f95f902fc7cc817a3e640bf0c4151fe30310,0x6782207f822028ff240881fe10e40bf0cb205f901f12fc35c817e4050449de3080449fe52e40bf223205f8f7902f47bc817e2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 697 375 [0x810229c41f126e08b1d21d824353f665a7a0934a59669d57d579408b4d7e6e25749da7e2a1e126910257e1f121a15cdca08836e404d61a8398f420e2a894c81b,0x6905501bce10d46fd448101bc62be7195408456bc1c0ddf09148462100ddb15f45501bae0dc938c4099d5440806e9844a41086e78a305ca310201b962be5a518,0x688352d1154167a39e6c4d9ecb0915bb01d4b440752d0daf66d488b451cdbace20fa9a82b6e2d147a86e066020ad98a32d08cb5a315bc11465a2208c12fd0ef3,0x25554b46311ba108908cb40442242967f8e71ca043e780a8d82d131c38e520c65d094e3a90621188e7b46245a1b11688e8dbacfa896b2d28c1767d44a3e5a119,0xcb023db29c0b39cfc571c23c30b6204a71d80a8faa20f89b4474368570c1ca7056fc09233352d1544285084266d045ab1d20c4232d58e906223f351969ba8838,0x42450895552da968241cb5bf421426c8b9015cf0c6138087f8fd93d0576c6c574d510ae5854f0575c21199046bcd5915d30ae78ae3abe2b860e20c19102b9e15,0xc336062cf86d3affd4aa19d0838aa07f3e912e0299e0c25c506d49b14cb061cc7108409ffa99f6d981381fb2b59b5d3328c41c1550d9fcd033a359465b4f08c4,0xb3e9243280cd8ea432267]) (by decide+kernel)
def stopd8_18:=stops 48 [0xd231ee488343dc85c817e40984bf131205fa28b42fc610507fce1840ff243081ee30804c9fe308643fd00c207f9a1840fd0bd205f845902fc110507fce0440ff,0xb647f6d9205fcea440ff2028a5f902b72fed0c817f488263fc6c4817e79240bfb040bfa44151fe10640b7d440b7d440bf0b9205f931902fc314817edaa68bf20,0x202028ef248081de27e40bf201265fa0201267fb6d8fedb640bf3cb205f903392fc2b4817a15a40bf0ad2011a7e8839008d3f5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 755 1352 [0xc1a8902078231070579d5f15e30ba009b8362bbe0a782004dc841b154484819d083892b1be5188027706e96b17451006013b8a741e7c2303cf899e9c0cd8eaf7,0xe0503d988b403a8804231d15eb095f15fb0049805e1c040f0b8afb9d057cc87d67115ef1b1d4857ac8579ccf428e20df108ae98133dda040f0812820be02ae18,0x801370c663a1024031ea802ae0e20370a090d4026f0854f1d45a6c31ea200aed5fa8035e4aa08c61ecc055c874382208154415f2a871c57fc00a182d99b28c46,0x2004dc2b1ea0b82b76102538026e1002b602826bc06bc9020743519e538aa6b0288d7b7d2a98e84096b08c6f8bc412be900cb84f66e845ac2881a8200cb80342,0x711402b60363b1743170450810706a019fb1c050a42049dd403e7000a390025a9d57c020c08051d5f9b895e9d3b7fe50051c204afc10f5a76be062148429d0bd,0x8c43a2e0180a462009dc2e01a23f2e967e9083623d31c18fba2108b439729c11027708a305cd8c61382c0603110d61e6c879b2ce8dba5ab59b0e4ba00aec6c19,0x36900cb874050845a06f231020419ba82208154402f50dd1c160b1b1d2d01607060221435422903525eab1c5d004ee480b8de6486118a5d21a73cc918c42e1b6,0x674028b91e4c82bc990050c4e02bce479520a006cc2b36f2a50ba215e379738e2c1e0d82b406cc2b2ef2e5e3100cb80c7d2e242e900cb8]) (by decide+kernel)
def stopd8_19:=stops 48 [0x147f965902fc7b4817e83e3fa0f902fc91050778a0902fef102f6f102fca447f291205f901c92fc80fa97f68a40bf202b21de42640bf185205fa0e8fe83a40bf,0x240bf265205fb6e8fedba40bf1df205f8d3902fc274817a13a40bf21b205f22b8fe8ae40bf202941df3880a3bc784817fb8817fb880a3fce2c7f38b205f9c590,0x9a902fdb7c7f6df205f9024f2fcf102ecf102fc324817f30817c3aa3f8ea902fc63c817e43]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 865 391 [0x12a831109e4b4624269203178d846067188a3044127922f51638c6550b9b6798261442350db5cc13c73586ea5a514b88284284d92e0982213a948c52f5550a1a,0xa408d442155f20536c9a4a35e0c6e36d18a5c10a41a06373462426921b4840253b3d3c9053a0b0b8584c8558c71893490412e9e48aeb90845a2b5e062f1b9701,0x10460b8a11154401d3c41421426f1e0c7e04427921c9740c7e368057ac0c7643b159f00c7645188dc055ac02ac61168078e04e032e29e48202c3648470e21267,0xe03258147188dc46b11680643484629741c14834d1890df0da121a41be6f584e9a3137ea28576c8e6c673d10b0f86fd445bac8099715442040ea31be6d1012df,0x305510ab782db6211cf15b4538a1e782c5e162b215773c622fa51bb616f9e292ef34e1d064f2d96b462417d21b59b3064f003278044ce4589c93acc588c0c960,0xe70abb845a018adf3c45094e080b1b8416330d50aa210ab98da14e317d20cb6b76f9ed188be927a149779a74ea4193c0196c5b2d68c482fa4361cf4a704ab304,0xc4f2557d20c9e5b2d98c477ca066b1b0e033381033396310fa2c761d172a82da06a81548f880388c4817136025b046e305cda0e032f81032f8389c48c6237014,0x9e4a28c4914e387ea793eb3c715ef09148623d0b6279353580abf810b6daa89e490538e2c06b627928164b63eb0591c2c8642b0678c477c90526c58fc0cd6b76,0x2815a763eb1653541164f060ceeb68f09ce30557d699138941b74125b216d27922d60ac583829de15835412d00c3be65c4f2557d20c9e5b2d98c477c89b0588c,0xb6b2ca41a68c483ee43752d85b05964103a8c3ee4da1a66033d8019ed6d1b74b56b3602c4e40938910165b63876d3c931c57dc2cae3065033b92d9b6279]) (by decide+kernel)
def stopd8_20:=stops 48 [0x176f2d1cbb781025dbc285dbc105d3cc85da0785dbc08d2ee93c2ede2a2fd73c2fde0e2fc63c2fde042ec13c2edb8c7f6e11fde142fde082f8854817e2f640bf,0xcdca30b77828bb7918bb24f0bb60f0bb7888bb78a8bb5cf0bb34f0bb7838bb78d0bb90f0bb18f0bb78dc65dbcb4f2eed35e176f1b84bb796965dbcb492ed74de,0x495515e68494af1251c5f8c1252fc494217e08494bfb511fc494317]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 647 416 [0x7922cbe166f0b359de1ca79e88e4868462b8ee1a25d29188dc16670089f08c36a43a9e8b318597c22d42e822bf604f1c41b45aec56ac5a8a7487044110210803,0x4e22721a08938d416830704dbd52de5182cfe1089cf3820d11ac059edec3a010598d5f88129c44e411df6f4f8a08c416f10f1fd2069c59dc02ce6144e432fd02,0x842d6605abc0b3190b5585a9de8218c1016a31ed3c5a7c5bc42b0c7169b16f3d027a889c86d4f62d2e05a4d510974d4168f20168b0aa2409e582de0b439022de,0xf24f4045b8c5bc4b78b6f85b6c4e51889c88b785f823bc4102015ce8b7a16ab0fe9034e2dae05b4c0b6785b2c2d8e16c3244e50dbc166f3bc5afc182d7616b70,0x20f2de088463a051ec5c2c205abc0b839139e7853c1170316f18c116a31e96c1c742dfe3d13c908c67045bec2dee16f316f04227227a5b2fc5bbc2dd616e7544,0x7370b99845bcf62e5e172b00b93842e463d551022e3e2de7a2e364ce5bc1a890b8baa0a14716db2b78b5995e204c744e45c4c2b7abd16f04e78d4b788b8790c6,0x10a4483f88425d2718839e8ba785d2c212e913501bd58a110412290379e0b8b816bb08ba38b7a113908c117431ee3dbc5cfc2e1e3d173b0b5b9089c8aa5bc101,0x3d8ac5d3c2eb6058fa94e29121a2eae4248c47bcc42ea642a88409ef30d08c4082a81174b0d7e90aa29128113d881e2]) (by decide+kernel)
def stopd8_21:=stops 48 [0xe10c821fc084323f8c32278c08646f068b22fad4c417c1992a3f9706647f066438fe181991fc199043ebd322f8295917c1990609fc18a323f8494515e48494af,0xc870a3dc335917e302c8be243191eec822cbf641625f0c6410fd04c871fa301323f43941323fc132b47fb2945f026528fe10c851dc484323b84321c7f0c10c8f,0x2d647f641265fdab8fe15ac8bfb551ff6322de8322dc20d916fa9916e172c8bf0ff645f080b22ffc322f9908197c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 750 1492 [0x15517b0d485dac923a34c3440121abf41fe9fb78138e8801f753cb63a22d28c100c6c5a21de125cdba460bb38109f10edb84601b7906fb0b5045d8c7a0baf8a2,0x9c60acccb43822006ec31890842049340071bd82f0605dfc02ef60400e592a88105ddc0844372845bd084088e1a2271a913c96f10176b73a01773229f505dbc8,0xf85510099605e3c1c112acc02db242f160e9ee6255f871003760058c207f0058c0bc3adc4a9f3e27d9d401bb02f361797544538bc985e3c2f16117875b007fde,0x31b168ff54236009617031b03bc5e9c6de31202f73bcc401e30efa99f0360bd18179b204f9b2d20bcf817970894666bc5e8c205e4d514e684021c696401630bc,0xc22741186d440171bda1d2733e0d436a3a823113881451869b0d82f66cf82f5e138cc0a1c07e7c0a8ce73020701a2f561fea0a38063641181e23c5c0bdc0eb30,0x3f6678bdd80531592cc342f803f61085dcc20536cc144e02ede110691ff60811cde967f8e0fb1007ec5336f9886a84b3f08c17b702176f5a2e7815d8da1085da,0x1071c8621d1d177700096f4da66808bc25a8116837e085e8c9becf04c564330d03e642305efcdf108421d276b9883ea430d0271d1168822f7e0442f3e1015700,0x1eb876a2071e930d1d3d8bc1801af5a6c734069e135e83886fd394569869afa82efe0177b00e388c73100396a883d9ec5dec3ba9b2ccb5210705ddd6e3b8ecf3,0x836a2a897e60a9705f1c020803960f102005cd512017c32c7619aa805c60f23e1b8e1c41a11fa881a7ca60]) (by decide+kernel)
def stopd8_22:=stops 48 [0x28b0fe16f0c50fe337285f94f45f88d942fca09c97e20a50bf16b285e8b5942fc3602dc31c316fb9917f6ba3f8a4b22fad6c7fbcc8bf151645f2ea8fe28ec8be,0x860c13f8cdc304bff41825f88d86097e2721825f88286097e1021825e84086097f385acbfb5f1fc5ac3043e4314547fae0c50ff0c5071fe303143fc314087d86,0xb8204bf0811c5f8c0812fc2042176b0204be101025f2ec8ff6c23f86081087c86081087d860c1547f8c0c1827f86581827f0b7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 734 1448 [0xaa2042402f9e1678bb1aa0a0174703ecd61a2519ac3822174316a007ec118838900be583e9c5d7c2173f0aa6bc3409c7442e762d0e0bdd89c10d2d116c04452d,0x608cb4382fe62d1090dbce30bf05f5c1c17ef54b440054608cf742fd617e7238bf19024585f7c00f785d9c08ec5f6c6b00a8de2c8bebad0054c4e0a17d33465a,0x20e5a5fa376f007dc0c0dad11cb781e302e1de1c2fc181308d6119680a180f00a0091c0839697e301618072376fa83006b404b781e2ffe42ff602fc17f72402a,0x6e840c0c0bf180e4c0be984400a182fc43bc328c17df0213e097b18275ba4789eedc630bf0608c900a98427ea5a207f0370e255f8a1487611968c0f838817db0,0x1780b2c2009ac08351d272de538bf58cd240c7c30560308cb4232d17e719ace7c02470bff88facda73e1cb40c38ad8fe6f20b880607c302e180f0bfd8f1242df,0x14220c0d8232d1046243086183f08204bf154b4382feeaf97e7bd4183b026f85088300628cb4382fe62d428100a04232de5f8460bf78b438306e0183302a820c,0x3fcb7a37ec617c061196818715a6cf631830b610843bc615d6e030a615b8309e10efa9688afc0dc38287dea217fb4104184b3a5fd4400fb818131697e3a308e0,0xd6100d4637af1250241fe30f6b7938c3b8551de0c39861bc5f8c35aa7a5a030ce15c770d0072c1ca79e80426a85f8c31bc490ffa888766abc4940d44097f512,0x4be0de318311e142272921cb796f0470d00f1c1c27a9ce496f41c550622c240c4383c9c10d4011bbd9ac340620c4e2061fc24b8861dc3]) (by decide+kernel)
def stopd8_23:=stops 48 [0x29d0c5faed862fc417e16e3ca3f8828e2dc417116e1ad8cbf1e50c5f882861c7b88286087d8633f087d88299f96e18afcbb9c1025f840a62ff804097e102a8bf,0xc294af13d0c4f8615d2dc644316e18344bb0c2165f8d5862fc309c843ec309c85d9ec36e18af2030c578638f2fed94317e53a3f860879a7d89c9e696e4ae18bb,0x14a38bf1814a5f85298c93e27a14a4f8528ae96e3223b8c885296e14a1a25d8858fe14a2165f8d585297e14a2ee5f060a5087d852fa2bc46]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 782 1572 [0xa1b7a0fa4c2814097c08404f7a86f133d04af4e8f41100ddc13a2fb1228282307f0f025f08b7d456983f8a57044b8aa8e98246a7529d4b85028141201cb006ee,0x24d27ca09ecb4a5f828b31022cd5a1e8288545284404df30cc9c42116802a62fcf7a8504df0aa1b5148c3345032aece6312349c630305014b4552d272de1a1c2,0x1a51968462107e086f1158099a84fd9e9588099a99e1c4236ad0f415113f4cf5628a6b3d1c137d55c89f8aea1a22d01530aa96d5084202fd0845b52de049869a,0x1a95f03cbf0054c27ca8f68af9681f540a04117e8b42de0821113f010d68cb4a311388262988024f16f24c30144f13272df52d0d67968145e465a4f52de9188a,0xb68c140a2ea5a07fe2da1a96fc8cb400e4c049957483ccc34d1347153b78058613e5f85779819442802a62955c82af37398a1051557220579b9cd201530511ec,0x4ca1c400b9810d446b8a7ee89aa68ec9ba65bc025705fd440c26182a96849ab8027e4241a68b52d94e30ba96806b65519c9cad19693828ad196aa968200b5a5c,0xa5a144288eea9ca6aa5a0802d6c7884072c6f401bb8a01660072ca6315a85704d70806ee028059b58780e582d040961691367156818391310465a16ae5803960,0xa1c280676280a004fc019d8563c8f3c778f00cec1a83dda85033b1682649b2749a2dabe3ea5a009d88e6299a6e9da6aa5a155c2bb64e930d15c0434a32dc782a,0x2806762c89578ec4033b0688e9bb4f4009f845]) (by decide+kernel)
def stopd8_24:=stops 48 [0xbc47a2bc50c7f143f45f980fa2fc37a087d880de8ee0c2865f980862fc3044ab3efd25595e44618bb0d6ce5f987862fc46c3043ec46c4063b8294515e48294af,0x317c15e18be0c102ecfb0af0c5f8be862fc954317c23e18be16f0c10fac41821f61823739f61adacbfb690c5f99b86087dfa5057cef457fa1c5f8cf45ffa0892,0xc080c6f181018fe1018344fa0c10a5f080c10a7f077880c7f080c10fb30189f0c10a5f877862fc305da63fb8060bb3f83040bb3e8714]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 813 916 [0xd4b780cc1924f8cc38112b7d97e08c23840308e568797e5bd0cc1853e5e1232ee0e5f0302e432fe03197b0c0b8440cbb865cc4e54659223b8cb589ca8c2e4477,0x99f138ccdaa5a0332e11ec4309603cbf3419199309f198f00cc580612c5a07d50281045fa2d0b787102918967735031192753c4b7d4b4460135421080bf42116,0xdd83466dc3acc4644236ad0f00e7300cd9866bc4e334e1d19a707118c48cd580e6f2b988c8cd38669c0ccd80e6300c0f8470665d6f31292f092fc668c303e031,0xc78695748338674411a833a60e0ce78aba4408101ceea7957486a36ed419cb55d235154b4671c1454e3c4623208de8c7a4670c3ec4086c572fcc7a53ba19bf0c,0xc0c5e309cb79ae01d7ed188104422d37afc1fc231028100d4552bf3717f28c4835ea1b820fe57e16e5153503a0c1196dc8ced8120675c5b721cfe67110201cf6,0x9cfe8cb49ea5bd2304b9e434a32d0679d517a8978833c634f512f1067ac6a0f4614c030a63d833ce1125e8678c6886e590457e24bc19df1a0add3eb1891a04e1,0xd058681c340635c683c6834160fc341073c147f2f0681c34063439f6e925e0cff8d154e79465a51893e91889d0cfb867cd52de33f60c19f70cf980636c33dea,0x462019070aa5b5163a1a96fc8cb4f40684c8113d9ae0344610d41a1f241f834360b64ef28685c84e735c40fc48684d3bc892faa063dc68081bedd224bc10e086,0x6243486c8e52b440d1f81a3b0d1b8154b438346608c4aa54320d178464728232d1248c0ebf068adee0d13ade82fc411821d4b6345628c4338e2f19a968344e13,0x34b645b371a571e8d1baa5a5ad22234a6a9ed446fa3c8208cb44349e04020805e08a71a4b20691d91cf3d44080da148c84]) (by decide+kernel)
def stopd8_25:=stops 48 [0xfb2b10c10fa781821f61960e3f8606587f065810fa0c1365f06081127d880df0fe101851dc484063b84064c7f701018fe101871fc304063f8406087d080da0de,0x1820a3ec3048c7d920c10fb601821f6182263ec304547d9a0c10fb0c11a1f6303043ec99c3043ec4443043ec64c3043ec30c3043ec8b43043ec344087d068810,0x5b68ff386063fc90c0c7b8c0c98ffe03031fe3032a3fd70c0c7fc81818f70c1165d860b12f8c447f56d1fc304507dce0c10fb0c13e1f619e1821f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 1206 1675 [0xbe1a570d7f50d8fc1a470d1f80f4dbb489735d98738e608f07eb54016b01b809d9006061a6b021a6754a71a6303f591e879c8634be1a4f0868ec52d004ed53d0,0xe615893db4009f806a3c95a022586a2c8e788d3787db68013f00d438044b1df869ec1a830225840fde15808d3f8434f61a7708d3983700c0c007a611a6f6b834,0x3ff91e80d39804ed519cdf983fd841aa306840406a7c5a0806a6c804ec2103d30d4b813d05ce8f154b4138660fee486a4c2bd022580f4c8042c234960029c0f,0x1a186acc20d578084c8175cd1ea00d0c355640d538084c75ccf61c40a462402d6a818d3f84230201c02009f8024c2048382206a4c34f6008030a1035161a770,0x60116d506afc840d638045b08364e1a7b06b0c08b6408d7e0181847824381abf0466ecc09e101eb7005ac1a355e00a5d5fa00c0c357604101e13e356eb7a8bd4,0xd3069f18c4ade20b71480ff0bf10069f48f6fafc6b5c1a2908f51024317e16f4fd411003262aaa5bd41ad3087796f09d022d8121d50204c0d59aa3506b3c0359,0x6bbc853e29081a111df8ade0726a8802371ec9cf70410d040872df53dd4486bac35ce1ae30d6f8479adce6677b339e76fa8bf8d6daa0d339211b6eaa2ff6f01a,0xf60dea2116fb7afc1f704113e34ce047ff0b7d4f61afee1a80e4d6f401764f84f1af7018181a5e81062002ec16f4084f690d79b5fdd23c0c0c5bce71abb0d358,0x102927f76912ffe801db2b787b45bc4519ec9c550d0060c86c0c4e8e36fd7f748f030308e71abf0d379163213ede35fe429f03932408043aa05cf3dd44838235,0x8172031b170d6f8205c0d399d3a96f3d48f030320393021b1309fb711002ec060697eccc4780176b7d4a7f7afee0d8780e4c0d858041b070a4fa03030060a1f7,0x17603930d738207c51886cdc27c03030193d411b330d9790d81927c6cac34eeba24081b08d9386c8c5bc0c6bcc35c6081b227f700e4c0d8fade21b1b09fba640,0x836c62749f5519fee02240236be06d6d5f8dab8b9646d4c369e436962de16e2012bc0d3d8b9a4208c35d60823138368eb7d4346d0c367e031b3b245cf28207c0,0x6fc1a16d4270054c5a1b70cd4b8a523041b7f5bc6dec27d5417fb8711ea01c989ede0dbbabf1b731ae80c0d2fb8e46dbc36d6d798db38b78adebf1a7f5c9371,0xc1aa47ea00a9806e6c81073c06e5c3726271b8f0dc591d0d7f808ac00a98e7eaccf4108c36d022b084119ee4e370e1b832380a9808ac5849e96c004b0ac420,0x47c6e7c375e1b8b00dd586e0c6b42281ba7020a101531396f48054c7b40811ee86e8c373e4710efc6b1c086a1c8054c57cd4b826a240b4e608209c84244e0189,0xd45916fc80a989c10ccc730055c04158054c47f9e0372e3dcbf771f1bc70806f0c377e14bb3fdce71b93204de7b97eec11ba30dc786e1cb5c7c6eec376e1bb30,0x272df5106d4b49c1be30def86f6c37ae51ff454e237a61b9b086f3c89d1ee6b116f1b0321bcb0240]) (by decide+kernel)
def stopd8_26:=stops 48 [0x8be3e11fca7c7f5c6831de18314bbb751fd5bc7f9c1871fe1870a3dc30e4c7f861ca8ff0c16a5f1c98ff6e63f861cd0f71310c5ddb88fe8863f8ca862fadbc7f,0x62ec564317c63a3fab98fe13e18bb2b90c5f5bd8fe9363fec0c5bd00c5b8611d2fade47fb771fc3225477841862df5062dc2e431761fe18be3131fd5c47ff01,0x60d32fef062fc544317caea3fdbe8fe187d4bf6e90c5f862372fac]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 1026 943 [0xf924db8d678f4b608ac423419116fb4484bf04b7968840938351211a37ce06e9d6f2746b81441ad1493829a32d01be754297e5a3b869396f08cb43502139696f,0x1c0f0e058701c91ac46fbc37d64ec7c700c37fe1bfb0706fdc8102bc40df98271bef247d726df9248ec674c6b15e5bc128c56e4922043883dc271beb247d726d,0x9b9465a1c272d1586948f938384eb78e118707c8e383658fd6382e51f4237eeb7359434835260a4e08cb986fb4520881c131a6b06f2dae4abdda7e37e6b72fdd,0x46cb2242052fcb4b79b24e3820178894f506a238dd5adf94489b2492f017771c2c94e6c923ba0d453825bed05e3856484041482de819c37092b472235993d433,0x34808201788a70437f6471bb35e520bbd8e1e41154d6094e6873684614bf04b4cc271c100bc44a7a83511c6ebd6fca6514613ce1a4a73659a9ac129c623c5bed,0x6fb4b353d29ea08e0190dddb4094081486a20177f022a40a42d9a500c4b8134b21d410402f04a7e1e76691bff08ddb86c1d794fb511ea68726e13529c624d69b,0x539b9c96f3d8c60e158da64402f04a71da676491b0f5cb21c549b4c9b24e3890bc1856ec157668a75c4ced12b6391189b030bed324696460ac13881b0b08a088,0x9ca71dd1a8b622df699c48a0148b79a2c877986733892ded14938a0520441dde0445bda3937791433a372de5196868a19d1b96f28cb4484bf04b7968bd1c5482,0x69e8a14ce03866c756c438ade4b88fe86a6c34361c2f0d40ef72a88499d16c45bd07ae38e8e339edebf871545704b7da5b1025b2d2df8e8e30df6f5fc7f0b751,0x8c386eb7503bfcaa210b3883b2d80c518134321eb8a10338e05b1c6f0c3626d9e4383515c762189f5a5b420671c07638ddf905b0455358aa6cf216d40efb5ba9,0x181e1e2fcda64710c3a4e2518836a5a6c92363e11ec4af8879b4c8e1f84ad28c1102210a2d0b783636a88d92406a214220e1d80c114ece381e06f1dae0d51868,0x902101e2eb7a47d4a4346724270e2108b6a5bc06ccc365e01c4f0e258103c4c95bec9c14db6c7233b280711cad0f2711b2b1465a1a3]) (by decide+kernel)
def stopd8_27:=stops 48 [0x7c5ba3f8508fe43218bb2a70c5f5c18ff7023f8d3862ec30ab97e13a18bf21b0c5f2f58febd23fee0c5f871862fd79c7f5e51fc524317d6fe3fabb8fe28218bb,0x997c4bf46bcc5fe65ef2fc6cc517e36718bf243665fb01b32fee247f1b3185e8bd862ec4d4317e95a18bf1790c5f5c38ff70a3f9e0c5d862ab2fc324317f3031,0x6662fc4662f8e647fcc7325fe65f52fd7cf317e8da3fe646d2ff317497f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 857 541 [0x631ac4205168093828b42de0a1b431465a0b58d9f8271dc74717c1a3505e538366e04716d52d1ce9116d3c771c570ee3c4083c7c08874714c4e8b78078d841a5,0xd40f2f256fbb60a7195290220c8071dcad0f2711b570465a1a840da9810471cc3a4e2369ea8836a5b50704c368e01c130e37871ac09ecb4719c4e37c0f2d1c,0x876d0b7879d9f992d8836c6104e5b08c13d1c870e8d443a3906a88b7d40f3705b14e7084203ccd6f48eb24868110e09c10845b52de73ea0daf86d6c038fe1c7b,0x273a4707c8e37a61b7339f21cb6bd1a833ae57a9ac1018ab0c17ad0b61c1b6f540f47021c8f0e96c27139d23836471bcf0db59cf938cb609ce943ba0d12d8e45,0xde29ce9978ef496f173a457aed88091f43bd22108b42de038461bdb0dbb873a506c7c727c393676a539d32fa895beedb9d22bd66c60e410392e0724c207da04e,0xdec082d82a9e8c621d1ca304ee749af2fb608e1391c6f8c916f79643d71ce925e3cb21e9670641b60ced82fdce9118e3acb60c57814ef0306e4111e0c408defa,0x8908395e01cab04639121cc710d3b6521caf820d4750872ac08821e7a3129301281de7bf33503d4c16c178dbf8729c08f608c7c887969462040a044851685bc6,0xb0927a0398603d6388c248e5f80f66e40db7d28758c248397e3d8cba434ec24fb04397637cfa81d546fb3d6b42072dc6c7450284446252a95f38c421072cc235,0x2f53e8e6b811cd301e2f52b1e2a890a6710734c07a10e21ccf21103d84968a4732caf35e7e398e03c5a2957a505cd3b092d1482bc4840e63844e8e79b1849113,0xc741c3a061422105c8e7f873ec873dc39e66be473bc83827a811ccb26da5af9100e75aa3b92090ce39ce03ea8f6a201ce7070738c81cdf1ec10e6d8f5216703d,0x23a1659fe38b9d282e69d849073cc0e5d8e7a7c6558c24a34f673]) (by decide+kernel)
def stopd8_28:=stops 48 [0x17c15f00be0f51457920f52bc3d4717e303d4bfb8d1fee2c7fcc28bfcd18bf2598bf6198bfcc88bfcca8bf5d98bf3598bfcc38bdcc38bfccd0bf9198bf1998bd,0x47b85ac02f97dc7f8039a1eeaf63f8cac02fae447f243201ef206403de005897caf23f888028ee242201dc2200e3f8608807f181100de8010a5f5c7882f87160,0x808951de10700b7d500b70ff805f2c08ffe2017cafe3fae3500ef57d1fe00e1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 681 1840 [0xe04ce02070e7d95e2b00b30810395e90025a9c099c8081c00c58578848414ee0793d4e79e884099c07a15515e8743c21005c6073dc0133b9e84c70099c53d9cf,0x749c3a46a883839d60e0e8f903a363d821cdb0813d4216703d0fa39ae10050e48101067142b03d0b7e81d170d41cff2bcc71aa0267010395e3a2615798f9f81,0x2d6399e270753c20ea58062c9079ac751c8026714621d431ed4404e3a7e0062c3a7603c743c3a161f474dc3a06143a661d2f0e9580f0e2551004ce1203d008a1,0x8201c40501bcf0756d5355913da83aa6106ad20ead908633579042040755c020590ea99204204040b0694620d626a00e58388100e2021a73ea0e8b8744c3a0e1,0x31c01bf004560473f5493681d6700e83903abe01d030eb390abc63073fc39f6042040758c02338757c204023391cf41b5100e7b873cc97a1c439dea803960e2a,0x200c5875bc201d5f2353901bf33c754c2b1d0f0e85864c055c00df8075ac07421b40456e7a59fe39b40456006fc5a49a31c508115b9e47ea2e7a31c500456197,0xc04661463e7e2008cc08755c00df8b4018b2bc8f8715e63880df808cc3ac6131c406fc0119815e2109460eb58062d53529679ac7436a23d10062c04e20062c7a,0x7aa21d4118045e3d2d1cd7003164118209e869f20117903ae6040a141ba88551bfd426a0eb38d4659e3ab6158e8b8744c37c41b075bc037e01050abcc7cfc06f,0x3a0d8c60eb98401a788fe992009f8747c00d790c669b223a361be0187aa22d1cdb20e69d2018]) (by decide+kernel)
def stopd8_29:=stops 48 [0x1f32fee747fb9b1fd7e47f6eb1fee647fb971ff7402fc38e017f72a3f8a4c02f96147f801a65fde805f8a8c02f960c7f8046e5f6c805bd0805b88ec02fae4c7f,0xed045f94be22dcc6227c3f7116e276a0af9c2765789de42bd009d95e27610bf042765f89d84495e204ecaf5fb1fee947f22f1fee8c7fba11fee7c7f1f3085f82,0x1bbc7f6ef085fce0588ff058931fe0b12a3fc162087d826eb2fdbb47f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 441 1864 [0x2074fd506a0ebf8383af60062c1c4b5f90d8a5083a763f982603aee36aa6c5203a6e0e08874a1b14a466c734f2803160e6c72250062c118020e0062c118020e0,0x34d61c1d93138200a788f8091f18c408875081090ec7933d0ea78ee66b01d8b1ba881d87026783b060e0ea58062c3a4e2519ac343880750c1aec871210235e94,0x628cd624e846f5acf7548e6d9e2b868ecfaa22d0d628a32d38c4023b361d447cde967e9028d898e20445a11f28c2701723e1192e3b26111f0d041a20e638ecb8,0x8d78e5188769c0149aa5a28b42304f476cd50476bc24089c4aa0a0d1dab11f8ed18357b1271dab21dd67b1dab00ed589d078a41ad79f042a968ed384568143b4,0x31c10053c47c388dc447c310ba408460689d54d61c67bb38c0c38b5c7ea0750dc1dab016385c030e4ba1d9311f0c06a3fe3186e85e3e2]) (by decide+kernel)
def stopd8_30:=stops 48 [0x8ace22faec47f09fc45fdd78ff43116f75a3fe244a8efd588b70b9c45fdd58fe20388bff188beba91fd71ac477dd38ff3b1043ff1044c7fe208a8ff193c410ff,0x2fc47c117e8de3f8246f2fcab47f0455a5f8b782b47b8b782087dddc8fe7b11767b117f88aacbf0c9c45fccc45f5db8ff76a3fe20932fc3c7117f7663fd8c45f,0x23ede25f9508fe23e5425f88f95697e4aa10bf4af085d88f842fd1647f459085f92a82]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 602 1901 [0x4c428a3358a462108d61c0f1c6a215d4d6251884235870305ca32d15ac7128cd62b29c60b80d4018f146068e4e2541d4d60ed9eed4419ad3b1f0308c0ea6b1d,0x8ac51466b04019720f45a1c14208c421168ba1d28a0e2271483884210eea086209c3a9696d1463b68c17a88421dd410ce31d8a28c019b063868033635d41718c,0x75869456e0188058e2a365d436dca31dd3d12f0c017316cd3159466b41c10e4bc301271638224211ac381d41701d6810da335a108e19ea26228cb456b1c4a335,0x7807180530de740096568be1c34d82022a9808fe028d077846211530b70445c1de082164c41fc0434ca68efe7432f09311a9534237a100e302342863bca07828,0xba8899fb21c44c101164c6bf014c99a09f10291e01c60d64cfe949f39c568d0f13eabf40220f380a0353e0a1193a827fc88086d4b70e22608017b126898aa0a4,0x215a6fc55b5504044531afc050266827c40a47cbc34133f2527ce71589a1e09f154148f9780261bce8012cad17c3869]) (by decide+kernel)
def stopd8_31:=stops 48 [0xd2cc5f4bf17d0af2fef147f4095e5dde18ff7823fddf8fe812c4bf349625edde8ff7763fa011f2fc47d117a23e88bf3423e5e9a11f2fdbcc7f11f6f32fdbc47f,0xdee3f857b7b97edea3f857b7a97e3523f8578d497e7363f8579cd97e15e20bf0af0b12fd2cc2bcbf17d505f8be84c97e805f4bfbc91fef1c7f17d045e8be882f,0x1005797e15e98bfe015e5f857a22fcd05797e15e10bd0af085f857822f42bc117e15f79a5fde585797e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 635 1911 [0x8cc7823a2b120442b58c420e08e886fc50e883f92f43a68ef0be1a71820856095d4670be1b5102aa2b05021d02aa2b042338e8ac03a119c2fd4561c4df8a2da0,0x63123e31208c104743fa8874154b7eeffd12f10d1d48c42116861f88751a237125e1a874a3154b43109c65aaf29c6238c484109a0105811a8681298e315870d0,0xce715a0094c6d4b4041a86f25f1f9b5154b7eeffd12f41a09a462108b4310280a1bce08d434d885632de794401fb06946241cba5ac094c90621188e7e465a06d,0x239e1ce74084671d15d4aa129e00fdaa2ba881081028575401f86ae751fcbc50528c48d51240c9e0a06dfb7fe897a0533520422d0c42a8fe5e1a099f528fe900,0xd04d20b43040202684038c1c3f250090405f639c568d0fa968082118a3f978499bce865e026838834154b4340a42150280130de7046a1a6c4b9f5123d824084,0x2c62435123daa9cf483821ce7495d4a7803f60d0408740aa8ac04108ce725e90c620fb934ff912e7432f]) (by decide+kernel)
def stopd8_32:=stops 48 [0x11fce44217e082ed31ffc0105d9fe08205d9f608e6cbf6f91fdbe4117e602ec9f1c5085f8e2822fc714415e64e3fde78fe4ae98bfe04ae5f857a82fc2bc264bf,0xe55e3f87695797e62e3f87698b97e4b23f87692c97e57b90bf4057a5fded8ff7b23fdeb8ff7aa3fd80bb2fcb9c7f09f0bb2fd7747fbd31fef447f0817698ff39,0x401da5f876a22fc3b5517eb83b4bf341da5f876842fc107697e73a3f8769ce97e1dabfe5fafe87697]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 699 1917 [0xa8c68710845a18c62468462017a818aa5aa1394ea0267f48c60261c04ea171e352d158712115c04551069465a1c4fcf4f741e140a1c4842028460dba18fe312,0x7f4d4426880f9c0436a07edbd7f70f740082c0680f2881bcf7cf870dc04c0b1c6889878e8681484e7010d15300c10e0aa804161ff92f51f9a0a03b79f125e908,0xf4809c0fd9064c0a1a37ba8055308ce79ce7eca0a78e8ac109028567f4dbaffdc7523d943f04719ce24bd2037473503927805f605036fdbff44bd06a40845a18,0x11402731c624ff945c0db46204ce080a0550065c08e886fd07103f88a03579f4ffbb51de71882309c0fc9104b695335d930c28bd80c390082989267e4aa62a8a,0x1c55fd41050c67b157c09cc8a57e2280d5fb1014f12604e604fa2bf18c40139893a9ce8758b827c7fa88141181e2172813990fe2281562e215ff13e09863bd23,0x18c40139a13a9ce96b1713e31893ff69b462017174fd813981de051068020e04214c14ce28019b145ea20b510ee829eea204f4a902982eb1e51544a9e2140f42,0x5467006cc54703ebece203d15f0411581e99d0033614ea2004ea21dd0699ec3827a83827a89a42a60ba040419c50ac0f42dfa2bf]) (by decide+kernel)
def stopd8_33:=stops 48 [0x115e17ea8af5c17e579a0bf2bc2fc217e082fcbf6fd1fcc947f26b0857935822bc585517eb8584bf161085ddef8fedf63fb008fe2c37ba5f8b092c97e1db90bf,0x1aa5b86b820d53dc106a843ec112c97e8e23fa38822fc2fc215e082fcaf0bf6fd2bc2fdbecaf0bf3252bc2fd824af6070bf2bc2fcabcaf0bfc857a00bf2bc2fd,0x1aa8951dfa8354b70b90d52fd1cc7f1010d52ffc06a97cc1a3fae341aa77b058fe1aa1151fe3261aa10ff6ff1fdbfc217e1ae]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 693 1938 [0x50e2041412101405d071025afa0014f238c34c16a657e08a0a3e9189869f27420104a3a118ce3b94749ca08351de118adc4210ef0e630bf420400a7843a1b462,0xf941fd078a41a1cfd4553da88a7b3d0d287105557f7f89021b841317afeff4029e04c10dc27c3f0ea5c3e21704c10dc87f0fa7fca086e1df5113047443c77028,0x7941a8863163c4555051601e18213101410041c844d1e6c74772ea2550a845cb667a55504563a37e8288298af6257e8af8504d0e89ec506c5c1307f41b560b8f,0x8fafc014f0ef34c5d15f1289f04126078643f96ff89f2883f88209b46b171de318838ce08036674cb405136298ef099438aa159c400cd953108a85d0267b09ac,0x2dd132d9867302c72ccc130d01718caa5b9accce3127fc5c15e618ef43fe2111fc4502ac51e2ff821186c42e0981d1aa3bc23f8c2e7c0d80a03c3234c4411934,0xc5d6660984622886fcb6601c64198efb23e05815ccfe602877d808a4621afc4515f57ec4053c04e604f88a312ccc158cf62e27c1126bf3046ba92e6982e2dcc3,0x53101396cc56b731be83605f304198873108bd80cb8a834d1e6cf456833a887500eb048be751166201705cc662b43982b731d402982e20459827a2b4141c728a,0x63a36843a504ac130]) (by decide+kernel)
def stopd8_34:=stops 48 [0xe1de0841fe1dfa09f301de4f87785297e153a09f301524f87785497a1de1525f8e78827c408197d7c63f89f86a96e1aa1265f87886a97f7c23fd00d52dd83c7f,0x53ff404293e602149f0a50852fc5c4417fa097c9f304be4f84292f97a10a4be5faaa8827ce8c416e74220b71023a5f200ef2fe907797e73e3f8779a2f4e7c417,0x148214bf085445e842a22fcd04297a68214bf0851c5f8c0852fc214217e08214bf1711fc5c4214bf4791fc4042843fc10808]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 637 1979 [0xaae202aa884632d17870a088fea5a37e5b0e2c78627855004dd5154f6a2045b35b9817cc44b870a1c288b6750a2017005cc1184e5b315accc740b51068020e0,0x1d6084621025a1ba1c420855445a0182649ac6203568a66987d4422a0463152772011fbcc9422a0313144f402937972838352d17d42a0072c215d042abd4552d,0xea126119e9a23fa968020e2d8710aa5a155c2bb2802c6154b4b0e2a85570058c2a9afa82281071080065d531c45211aea21057f1d1545188514e22f11408759f,0x4e75164d30e20a15449f567d6924ea23d4aa5a2fa85050780b181203070810350440a248810cb58c45a90099a609a9abd4552d3135714d1312a61c9a0552d10b,0x40200e5813618e155512e7012c7e00e58a229c45e22810ebdc7fad53a0e20072cc948710845a1d450e7d8715401cb024a24ae704c4376d106ad378a7529c0d27,0xaf421588a30313c080163021126a34869a041500b19070b51008561427b041a838801cb28b229b2b9c448fa88c01637ba968979d094e021587dcb88e91f40a62,0x1462100856a8aa210aa1411]) (by decide+kernel)
def stopd8_35:=stops 48 [0xf38827c344515e48344af401a25d8688e2fc606897f7ca3fe80d127cc06893e14ba09f3014a4f89e8827c40ae96e32220b7102165f8d5882fc40bb97c80214bf,0x60cec9f1e333b2defa4413e64e20bf475105f8822f2f89fc7f0fd185b87e881473882eb2fc9fc417e1fa3041ee1fba09f301fa4f960e827cc16093e1fa5825bd,0x302021be6010837cc4c106f06f882ec37c417e21c04bf477105f981170de3014620de103c628e7d03c64f981e327f419d93e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 594 2010 [0x1f52d004ecb848a669aa6e991fd4b4013b16c38954b42ab8577c99bcc552d2c3895412c4098cd9c6d01cb2319822552d10b57421c01630710680a03c058c1542,0x7f52d3d2d8710099f04a0933e19486a7c522005ac517c5231881050111c08a20402238f864e3106f1544a749f1cd44009d9073e490e22d04c9344d934017f95f,0xff92d017b009d4f9e5134503a04d1338c1a88b4016308633e7914d5338c420058d5005ed53e8924d9346b28c452ea01498b50a58be2908c2a11694f99d441444,0x2dd4d0a689a093f4c8fea5a7a5b0e2041196968a1a51884119696718b1e352d1587e086f678ab0d140b3c4aaa70d04236ad0f408427ecf562ea04056386cff2b,0x1260e080838b61ca71d31e22d37670107024ae1c108c45a6edf96da319d1563114013b0465a5b41cfaa50069611ed44718ecfae46a7a0149aa2004cd3393055,0x445a2a821823728c45a81fd29cdb6621021a11e1d447a5196a42572882c324c2fd7202e62d94633a08fc400bd84208280b1aa9629a8841809d8b684215ca3102,0x1a8b34a3c013b11f8a3303131b8d]) (by decide+kernel)
def stopd8_36:=stops 48 [0x889f30689f30389f30d09f31209f30309f30109f30089f30209f3020519e6090833cc0858736cc06f8836cc06f8837cc0870137cc23b8837cc081c6f981820df,0x5a09fd0389fd0d09f91a09f19a09f11a0519e4846833c4681c6f8c11a0df11a021be0846837c5e4417c60511e60513e60911e61813e61013e602349f31489f30,0x3045c3f84722fafac417c1462051dc4828c41dc1462071fc3028c41fc20f3cbed0289f61a09fd0889f3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 765 2024 [0x7ffc8454a445a20c04ec84215ca31071201071c622d37015707fec24ae7188b4dc6fda319d0ffb8111eccabce30445a01b9843fe61020417b5273d006e629462,0x8b431108cb7d0e207fdd53d5907ebd504f41ff354f5a438bd7935c38947e2402e1ffb04026200f063fb6200b7b1200b98a319d47e08a702007063cdc4790018,0x2ee10130c0407e17600a58806c9101d8480dc8f510198b43080bc4056a82025f8809c10118806c05fe402961012fc0403e17600bb8806c900a5881e6a7a9221,0x2fbd190816c07d60427e040ae2043040460814c80293102782320599de57a53fbc9683b0812c408e01017700986003130408614403605005fe57a606905e9c8,0x27f33da88029302059fce9207f103d81113f48819c90404e5024806263cf9fda42077200a4c40e6a88206f5a8f47640d60819c7a12351d9031810ec815c09e9,0x6b040b676408e440560223280e6769f227f5915401a30463ba8bc9928c209b104b99fca90e79728824c411e04411600a4c118efcc90480a4c79b2ce0410e2083,0x821bd0e62114e20052c6e0aa7a90881fc103187640964405e01a3040533acf8d3fa488052620ab105380293046103d8f1e510518827c2052601a308508149820,0xcf404166f0a50034613d20af787280293220b303e248710ec0445a01a5812082bc21078b201a587ecc718876902a328f23f5ce08c6005dd51168aa088dca3116,0x5823008fc0418e20c32a899c023f086720bf2108c700b3105d80d2d515e21c54f101a58042c2bc20bb08e7d4034b105baa0221842044416e0402cc2034b2477f,0xff87f5de8aa2108837c106d804ec2a88013b220d70704568834c1c42b4106b810e21dd3ea02419220d308c7d40483070476823004ec24417e020cf1065aa01a,0x1079840d4046f0eea1071820ef10758453907384838c20]) (by decide+kernel)
def stopd8_37:=stops 48 [0xbc1084c7ff00420ff042071fe301083fc108b47f821010fb0420664fe0420a1fc091e4bf7031fc138197e6ea3f9ba822fc136397e22e0a3b8908b87708b838fe,0xf68fe3a23f8809f0ff101051de484043bc4044c7f8c1010ff0c31010ff1110be111021fc5622021fc8ba3fa2e842fd16c7f45b085f8211f0ff042051de481083,0x22f8fe4843439c40e687bdf88fe7b23fc81028e71032a5f30a8ff7de3f921820e7903041ee202f4af101165fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 764 2109 [0x14b0d403070218243500c1c2b109f20ff18847a03e67c1287504366bfb802961ff0d8fc314c801cb0782182600d1aa1a64980446a8899411dd444ea202808de,0x40163006026eaa229d001761ab2401bb168658037637400ef8a8e0fd611e1b2d14c1104f78407c342914e510e5c048f9af300ea096af55d5b41a228c12d35cdc,0xfb80ab94503f98042d073e9998f9f03e063a5a0f866b4707ef1be0668d0f172d4450d1d53010b3fce3e6b279f03e0647ca5a00b1c00b181fac6bbdccdc9755f3,0xc620f7503d6100e1f70100b313d4123e0a6e9802f654dd310a70401a53839938ef34e1384c428c0ffea4e1663ea07fb6bfb8af4e838181e500bb23c340fee037,0x1006ec215da580dda0665b8e881fac097f9ba009fc541c0c058c15a49033101b822da802c612f55d5b010058c2d9c9ae00bb90fb37a8810ea21003965118da48,0xcebfb80b1a1367017433d940a5fede4a3f3c7cd1beebe564c4547dfeddcf3c6ce3e6a286e9a1df602502c04286e013f80058c8e5120e605de2bf006ec00b18f4,0xba2d88e86880a12647341adcc885993753afefad5329c49c8f881203b314cdbb910af47cc9d028a66c9d2627c532b9b792215691993a05002f634cae6e9da6de,0x659d48f9bbc39a0074c5f59c05231887589014017b2402c65d9c6cd1434a3102115c42dc46cdd907200bd81b99473bf3723e6ee3f422bd8ba15515410c12d5ea,0x2f623f2d3d2da15d4431880432c805ed50431d1b3411f30c7a968ac34c231027a5b0e2108c7b3d32625730a03a648735398834b77233b4dd32085d83f5c02f6,0x2f6482b988a00b181bb941c10cf44cc401d32402c6619c5cc6315440846126]) (by decide+kernel)
def stopd8_38:=stops 48 [0x7105fdfd8ff7f23f881452bec082fc564417d7ee3f8dd8fe13e20bf2b9105f2ef8ff7ea3fec105bd0105b881c28e7103851ee1e620af0cd105f880b52fafcc7f,0x18ff8023f881572fc274417e43620bebff1feff47fdc2051de1c62051de208bc51dce0a2051ddb8417e1c620bf106aa57881457880932fc3c4417e15a20bf10,0x121045f8a7821c7fa3e8fe091f4bf1ad1fc10d697e29e0ad1fe29e0821f631e20af2a7105f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 726 2144 [0x515c434c43cdd802f60058cb1825a00858dc899bb1088974a70c8fa005ec20463abcd6805ec238645cdd8af005edf730058c7a0515a002f6425eaba2d80802c6,0x3839871090233d05b3479accc4225bd919e6403b3086d83f6cd73a90b3779333ee702cd4428398e96310234c05ec5d61c420435cc73859871210231c1003a6d7,0xe94633ac78804ed51bb9116808fe5b5515c42103504310033e0ea211696d0012639dbc947b8fa8801632016fcb61c550438c30cd5c819bb22240163070437cc7,0x59f66718813d2d8711462270110eb0ff37600bd954106e6445a21013b16d545710840d410c400cf8328cb4b6811ea5a020e2d8710012621303cf15cdba910e71,0x516800b197e6eb338c422621107210421fe0068c200bd8043ecef3141e032e0e5504622d102f331421c0163071087b843cc77ef7338c5511d16808778058c008,0x96ce310aa5a022b047a1c409e96c3881005ec81088f81739b3c01d354d6202f612105422367398d4d62839ac56b02803a6420408443c25d9b9cc4d61a5188230,0x87c8f8510ef0cd170a6ca47edd1b9a57cd96200b1d6e1c113716c388b6804f4b61c427a518ce83891c44cc02c65796d020516802c6104608238897844ac5a5e7,0xb345cb9f14ca3a1f8208752e1f1764c113c0fe07c51b27ebcf822781de318c98cb8222e0ef0fc04de83e541ec98199847f10f8147589f28680fbbd08a6289f38,0x2607d47c54c379d54d6bd880f9]) (by decide+kernel)
def stopd8_39:=stops 48 [0x96e38e38bf1211c5e8908e2fd85c7f14f0cd2fc71c617e312d4bd121185e8908c2fd8647f14f08b2fc71c217624210bf14f1810ff7071fdc1c217e29e18610ff,0xe10bf1ef045fb0e8fee163fe068ff8163f8e3e0497ec363f8e38d697e38f48bba496a5fe038ff48484bf12147f2fc487014bf2211fc484884bf1211ad2fc7384,0x2081127d8270b2fdc347f70d045fe088fe52e38b722314579118e2fc88c617f81e3f8f78e2fc7bc617e3d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 679 2159 [0xfc0931d7a98609f00afdce5fea3e680666d4fddff5f8716b0f13e15053d8e87f5f97f8ab727eb046310015f97b033322ff4f8c620b4d5fe083dd4b70b3d8057e,0x81e804c053a9ac35f3c38e821423deb057cfa8b582e707da159b05cf1d6ac1131368429eb0e787e47ca0baf66c463e0501ab541afeff00543029851d4d0abf1b,0x6203e6c12157d441bac5082a1b934aa227535d41568a8a0b58af15e6b102bf0d262ac2ab4c40266b15f5104f14f58a02bf2a4c15abd0e96dc63e0501ab02698e,0x5ac17383ed0acd87e8108f397f88993fd819989e6855f97f8af64fd6192cc0ccc09f449f382149e019988e6affafc5504d7ec13e12683e5121980666e75535af,0x141117f853c10aa08221da9543acd39e31822a8ef0ca4c551de1c0fc113e3a18ad1aca310aa6b043a87f11408759f1d61ba3bea25535a42ac14d12620ab582bc,0x1ad02109fa0d66b3c056302276116eb0132a1024216ba803a64204842d750d88b6a204a78ac10a8eb08c1358214f42a9ec5673820520f0420261bce1ec0fa39d,0x54802c708f379755f3402b3061ce29853d02203e5186f542e2a8840a42cf19c34114cf1365a]) (by decide+kernel)
def stopd8_40:=stops 48 [0xfc2f4224af08b0892ff04c7f0828224ef0811298ff1810224ff0c3081127fb878fee1e10bf0428224ef0411298ffe008224ff0438224ff1808224ff0568224ff,0x94517ec0894bf4044a5f91284697f48894bfc1d1fc894d17a31e11257e0d8fe28a11257d80892ff0647f09f0892ff05c7f1c28224e70f30892bc334224bfc151,0x26c717e136d0bf901365f8c09b2fc26c217e0826cbf09b0a92fc26ca8cbf09b6252fd88c26cbf09b6212fc7647f09b1d92fc65c7f09b1972fc8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 626 2177 [0x8811d6088560a0e24c093002b37ba808ae58c03f32419c653d0222ff38c46e01802649ad629926118ce075101bf3e14151f34e300e0c843359c61430547cd38c,0x9fac31dee8463a91886303138c4ce030e471891b89c6267750462427f5013270507089f8400e9b58ecd3005ecad02aa6b035ada3120442b0a78eba8ac0d2d6b1,0xba434e140d1c157b03608107059eb5871be02ae8500d785510c657c12b82028114600cb89c63048fd4405171d0e1388a42358c657c63f18c40fe228a8a3c567c,0x42604fa792557e20070c510084cc9a4f8f394f50403477b04f8fe20084c08de801df150794084c0fe00ef93ba2c34a3ac4f8a618ef44ba4780ef8293ca010994,0x841444e8e79b00d1c3515e07ac7100d1c0981e8e7a1d601a3829ec65d21a703477ba86ebf063f1021373a4780e18293fd8109914afc45151478af64fd61ba60,0x7a64afc4016311f10084d29d4600d3bd89f1e742538068e44b88e91f164fd810981de211af1bf56ea14451f621e2f44abcd685303c5531b4c6aa9c2a034702bd,0xa850034e11e9910058c0b26329abd21a70347050069c2bd541053b81e4f539e7a200d380f42aa2bc0a9c005985ce90025a9c0d1c73d0059958068e469ece7a]) (by decide+kernel)
def stopd8_41:=stops 48 [0x8fee2230b7401f65d87d8e2fc607d97e1f610bb6271fc3ef07cbf0fb1972fc26c517ec026cbf401365f84d84697f4826cbf09b445e84da22fcd04d97a6826cbf,0xab0be62d1fe40c587bac08b2fc8047f18b021fe186b021ff11617d116043f91847f461085f825838ff04b2d1fe096043ec114587f021972fcc0c7f303045fe10,0x41d617f8463fec585bd0585b88eac2f9608197cb070a3dc335617e16ab0be2a51fd60e687bac48fe32]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 788 2196 [0x4ee42a8803470812b8a03c069c804407844e6a84e113784226b00d3920f23e44ce28c1402aa01a386703a67d7a10898c44bea8846bc6fd1af4804a37e81135e2,0x8a2caa08b3823089fc0a532bf4018188a1c2445062530d3e4e44fe041a8efa8842b71020803eea8ef0e630bf089ec084f887430225b25ac532742034e483cd64,0x21701bcfc7a04229f008b98401078050823f845bc4e01e58347613a8d4229b0114baa01e5848228b210452600f2c22d6271d41e451e03cb1ac1100c0c008fe0,0x9f2992e91e01c61ff468c9863bd02550fe280adc923d04f3582118805c5115383806f622a33bc45dc6c3fc6222a7067c1de4546360807101406f3ea0ab744410,0x4279f22bf0e915d8122af1b44556cf915b88f91599202c72080f5b9baaf9a6e5322a705b82801df115784203c2002ec141eb70501bbc8a8c6f9d23c077c11558,0x34e22c727c4005d8203c2032283028027f116186dc0069c9fafe3f145188069c4ff600426afc45151478af64fd76e042604f8f3c9c6294c148cb7f627c204c,0xa6043c93cf117b1b796463e69145aa116988b2c877dbcd31f348a1c88b3d6e458643bed2380fbabf009fc23c069c4f22cb00fb8afc027f0adc9e082afcb401f7,0x6679ac76a23d10069d508b7c4e20069c7a045c62a871e45be0d0dd478e445fc47e84229306af62f510114788fdbd45cf41c42114788b6c88b5d2e26b0085c045,0xee025313de190e5a0914d801a72bcd6822f3010b84295e6b1122e7010b84069c88aecf148a102170822971177911758094c0afaa10e117382308b8c034ea8230,0x1a7070463c250069c118020e0069d8f24ce30462ccf005ec15be045e60400e9b59c608c3878a6dc2ba114b8323e0838295e6b59f810b8069c4f22bf2bd1ac445,0x151045fe0119b267845f60e11358069c3a28a323e1c119333940]) (by decide+kernel)
def stopd8_42:=stops 48 [0x8cf7903028cf720b14579220b2bc82c717e3082cbfc2b1ff0a47f3cf1c5f8c3cf2ff09c7fc251ff72c2fc38d617e45eb0be581265f878ac2fd60bb97c15ab0bf,0x1462925f05186997f7828cbf0a31512fb605196f4028cb70a344a8ef0830a32df505196e1461fe5f051f82f971a0a33bc28c70a3dc28c7343dc28c604be24302,0x75822fce022efb022fdd2e047fba0438ff3051fc118297e1d23f820e92fdd072823fdd02b47fba0410fbdc1465f87185197e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 541 2240 [0x42c811df8462358a34f6aa73d0711c6204204213626704343750baea20a0842870069c2aa6b08c9718c28c6144202d43398801a72c608cfa5d09737b991f029b,0x12d8a30423053025b0c6086d4102d7014025b12b289315a462a8525d63100262a9e829d4288a3100416028810041613586ac65b0e0807101406db48389010580,0x46298c41188025b204918802d75453188630434630073c5180406a7a48c511809b3ac6258c41188568a310ad54292eb188095909c9315d458edf009308378098,0xe0ef12a85887da6bfa4068a9dd161a51d627ca18ef049311327b27ce91e01c61ff46850c7780fb973e5a86e6cd2e7c2870dc0dd09a57cb972804360f7042037c,0x691e01c651f2d30de742538ecf63bc422e7cd30dcbcf9261186e91c141186c478bea6028e0470c3f88a2a28f146c9faf3e5014703bc6331325d200e30b888773,0x54014b0280f76a2a823186e28e8423ae23c13053279b423a8052c90a9f1347a39327bb49f74310fe238e7792]) (by decide+kernel)
def stopd8_43:=stops 48 [0xbb3830bf182ca5ef6185ef6185fba9030f758b1fdd04597e1d610bf3810bbec10bf741151fee86043fce9c7f3a7085fba193087fba0c3087fba885f3a8810fe,0xf0eb1c5fba1c28f73838bb3838bfec38bdec38bfc2f1fdd06697ee82d4be38d0bbecd0bf7439a1eeb1a3fe168ff20e17723b17ee8654be0eb185fba2430f7383,0x5c70bb5c70bf742025faeec5fbaf05f1c345df6345fba5c68ef58f1fd20c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 882 2271 [0x86cbd98cd7f13e31884f97cea20f618cc2dc0dfdca23a239d14dc4010d8e72801778123953e28a31010d89fce84f941105ba3705fd1b85a88230086c0839cf7,0x1bcc11cb57e90a9d1347a15327bb1de6f30c1d394d3e010db9c400e311f42fe6f30129c7750dcb51de70dc0a1451b8874e748e97f05151478af727eb04a31880,0x38525c4010d839e8422967e9fa7691b93cd88e7841a8853761cf1239df9437049f6eb9e3e05f70775005dc28f6e8715410e3a66e28e8423ae29820556279a615,0x5c504089932a36213f283b0474dcf08c7769a36ea551930e3a751d8467394177cf0e3a539e08a429f853dbb39e150a59fa7f505005995a0d050d3bbf673d0694,0x8111d1d808f1849f88e9eab620aa890ee9311e82623be678820f121d8511d1553d0e0260869541c11d808ed803eb147683453144c01572a63a60436280b78047,0x46e3b15e2bc420e0a684fd3b03715e845a8947c0a3186e50b15e21d463a7609b80496463883715e02608f386a3b409fa1dc0f481d9e8869442404360e5a6ec40,0x3f4b13102ab2288f784427e5a8884c76af08c41a840aac25cdd14e6023d6a8a9871930e4a63b282084fc45454ec579457889fa408086c22cd0ac45493357a1a7,0xb388ff8408142b03c156c046fd3f402718b50aaa20086d5047ec0dfd4c7828b608402608423ee0e086263b15947621a09d46fa26e9d411f30708e602de282511,0xa274d0155914f4d312072114e00980a60201558639ba35cc1130480c05017a029c61ba17a0dc407d42a6599e9268022f001c62c00930e95026e7a8013040]) (by decide+kernel)
def stopd8_44:=stops 48 [0x207b17fd98e4bf1e91ffb0f497fd83a4bf3888bbec88bfc311fdd6c2ddd502ddd08e97c71517671517fd9517ee912a3bd64c7f741065bbad45bba0b92fd6447f,0x2fc594234bfa42ca5fe1a8ff8663ff6145ff68c5f92ec5fb0ec5ff6c85fa0ec5ff608d2fe9762fcea47fec7525ff663d2fceafb17fd920cbfec6565ff663b2fd,0x1d05697ee841cbf3948bb165145f8b2c62fc90b297ec0594bf165c85fa0165]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 772 1154 [0x12258740523746ca8ec6400e312318917c0049801af122d90473e46ca906922b846f922995428241227805e01760244b01ba46ea7382f0243b027a81373de92a,0x727438020e246720247323652463122b891bd51208ca723a3236ea4239c917c0489e108244b146123583848b6412298f608f509b749233aa8ffe4384846102f1,0x985ff9d21a70923cec248b2f606c0919c14516c2487123f8124770020e040f408a10920c48f6154420041c8e4e4921c874920c14f2a0d247f08e923d9542a247,0x84946050d3bbf750d8a38a10490dc11fd89fed7f4469e2bf1145451e2bd93f58646a65fc13e12038550927c4936117f23532c67b037240308f2497049262791a,0x493e4492e3d242b21210495e03c6fd5b0449564aff607a35a24a703b44936124932bc48a70dd3b057a0424a7024e90ecd88409e8d423bf21108ec928c0782875,0x4d189002e60e0881e043615446e3188e126183c24bf010d84223e6e918ec091ad50041c154224bb01f50041c2092ec1c24b72092cc7ba890bd06e210892bc078,0x51c228a8a3c567c9fac3075de0481623ff25ac92ac4e12719049be021b21079ac936c876b1882724d70043624d302478623bb0a24cf12658931c078208c40ec,0x71884824ef011e3954a7093ad511aea00ab8f4b609dd41154415f28c3738c41c480065c0aa20370e20e1bb3c24e70d47547cdac62a8843b03704106a3a91c474,0x104941c12738930c13c940c223e2220453750042c49fe1093ec0290125f842093dc05021b0834231d81441c4206fb3c24f30d4756b368108421d882be]) (by decide+kernel)
def stopd8_45:=stops 48 [0x25d93c9c2ece2cb97670634bb3840a5d9bd9c2ece0749766f23f9c18d2fc8147f381d25f9cc85daca8fe7101778723f9bb8fee824cbf741e25f9c08d2ef0dc7f,0xf87a3f8758a2bf0ec7f75b8bf741c65fad18feb423f920eb2bdd06997eeaf17e70517672317648e176c0e17670de4bb38b3e5dace9c2ece1bb9767166cbb38b3,0x489c1feb81383fc10e707f82087707f87282707f82b4e0ff0411c1f6b4a3fe1f8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 599 2367 [0x921823005cc84128d8943c0247e28c01730731e8b623b86a0144a3e1d0123b08946d525c945c3184a26112878420942c00436a8246e13d25071554350aa91f,0x4a7625371299894bc2ec4f92958343f892b9de1c124b53cf4949c3a9188dc11de210bf864f5b3041a8efd8c2fc25230089f1d0e0750491caa7b5116c004ed51,0x4e4aae025530bb1de4a560cbd992a793f50952c24ce126317e08ef1043b035109f254717e7a6b892f8496d510d45f9bbcd1b252b225472014b240d392a18253f,0xaf667127f071d8849ec9001ed895dc4ae6256f12b58d73da824ee44ace25630904abe255b3acc049cd515476224dea8851e60055699992a5912958126b57e903,0x8d51d8252e0e2120967c4b369798094984f4b61c7620128f0704a2c22259712c9aa094383880fec088bf0963c4b1604f4d712830080b98b612c38960d5095fc4,0xb071009598114ef260255e0088c2449cc04aac21a4b3e452624240953825b30706a12d78021b08692cd92276988125ab07262220425463751ce6094d912d3896,0x46ba464b860257e0e20024c7b25c3071020201c40434e7871c6602576a80346a88506b41a4b4e0d374c384b7e11ac392e21a4b461096ec02904262104b6e0021,0x4b8e401760c45f9fa70314788bf418bf3e80c9f3eec0cbf7431a7052f67d5c0c4012c08bf418bf3e80083060546cfbb02fc3]) (by decide+kernel)
def stopd8_46:=stops 48 [0xf7195705f1218e0f79031c1ee116e0bf0919c1fec02383fc22a707f9a08e0ff1811c1fe22211c1fe32611c1fe18611c1ff11c17d102383f8146707fb004e0ff,0x82fc2b5c17e20ee0bfd8e0b7a0e0b7129705f88eb82f912a7077841b82df5382dc2e5c17e202e0bff0e0be5c69c1de18ae0bf1c29c1ee19ae0bf0b5705f0e68e,0x722472fcacc517e56718bf245665fb02b32ff1047fdce0bf0e3705f869b82fef382fc615c17e68ee0bf093705f878b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 635 2418 [0xfb47b9ce0657c050d3f38197e1eddf7ffe3ce5fa0ddf6b5fdc4020dce065f87b74285141c4043e27e75fd232dafca30557e73d4021f0177806a0aa8ec481100a,0x2f50537651828272da8cf0d484087c05012c354765182aa14970087c5182827b737408b4613bb4ec5301a82838912608805739ee51479edd031002edce065f8e,0xea1001760cb42305e010f85680a71832e08e3cf8f47ff04a3101f7809bc1880d442258e112e0261c7651828429002594462104e01a108463d3dd821b465aaf15,0xe0611880fbceab8082463c4788651968043e0010702208c04d2325d9d080d319712cf1460bd5412cb54155044e710705e0880fbc032e411880310705e0880fbc,0x88e8b410710bc38043e43192e0840410a2d01003ff0710043e67a8812df1bca30500a2d012db010f8a3050aa23d32625ae08c02030043ea7a012d354141c48f4,0xac38df46b10bbc61446b041401571e96d210855fa823a21bf4215452e5182805168010f8a305081204bac2a828b4021f1460aa8812e71bca3055443192e2422a,0xdac50e289273d0eb00dac14f632e90d381b5bdd4368415]) (by decide+kernel)
def stopd8_47:=stops 48 [0xf28c5f92e45fb0e45ff2445ff2545faee45f9ae45ff21c5ff2685fc8e45f8ce45f9d78ffc8ebcbfe4c8e5fb22f22fceb47fe475a5ff22ed2ff932197ec83c8bf,0xb098ff707343dc606e17cc9a3fe218ff3865c37c90cb87bc81970f72831fc5cc515e485ccaf1734457ae1732bc5cc717e305ccbf64b1fd9247f7131c5bf2145f,0x6ab85b87fdc2f99447ff170bec451fd71ab877b278ff3ae0e37ee0e147b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 741 2426 [0x26fd082a812097fc07a6fc55b41c25fb01b580f050e4042caf35e7e4bee03c4578a40096a7036b0085815e212097dc203f473c3c97cc7a01b5810404036b140f,0x285273d005995806d6469ece781311811dc349fc12a88985c078130f8986c4fe118844c2e03c44c26260f201260b0af6a002580f47a4c0e1a824bfe03d202603,0xacb3f027b028320216578ac02cc1a078808595e90025a9c0dac8042c013d857884287703c1025f354e79e808207d4c7a8af1dc0f44c4e33f173a40096a7036b0,0x5208c401b5aa203c13388ac0faa263b131b823108988c078898cc4c5e4024c1614811e8002580f47a4c0e1a824c0603ea803c7ff96ea84ce85607a4df931580d,0x4084997c02af15801258d15e4c56140911ac97ec07e8409ec9079ac996c20401b58231132b8f4384ca6009ec4c9e04989c8f4992ca0c824c8e2643131f80f359,0x3013378400838147a08260304cd68fd02118020c0085834431880423013338aac7d45539e0211834a30998c539e8ee1aaa25515880808932f84405132f80de7a,0x4f6268b0049604fe42726670ac262700ab8267f0125809a1c20140125899ec6c9a0c133f8140a1131c024b133d848eff9e13358404cee3d099cc4cce0408266,0x6c34d613458092c02638812584fe415e2638bb010b02bc2339ea20d269704d0e024b54284d2e04d63a022009ec7a022189a4c205509a3c1c268301058044308,0x35783835047504622607004f65503f009ec7a011f9013558388e726031353909021353843a4d3626a30709a7c1188405a6269b544fa427266b0ac262b37c024b,0x2262f0dfa84c1641]) (by decide+kernel)
def stopd8_48:=stops 48 [0xec1140813f4114947f1eb84dccb84f4eb828cfdd70bf0e3b85fe268fe29370bec4b1fee06997f7ae17e2a370bec491ff65c2de85c2df11c7fb88951de10770b7,0x5f86b942fc35c1143fc674a17e08a043ec5fca17c2fe08a1fc0858cbf045058cff1bd0450ff0580b7045301ee08a603fc31c116e18e08a1ee18e08a1fe08a163,0x22838ff9008a1fe50434bf2bb285f940872fc1140873fca0f597e1ca50bf0e50450ff0cb285f94b45f822968ff283e2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 819 2444 [0x9cc011f8019b0684ca60aa08c26b7004f60413278be609813598dd4264b021d28463394027b0093378565009ec5193f8704361c4047e26af04d5618c45006bc8,0x189a4c4da6126cf04d96008fd6c9b0c047e01269f2268f0009dada26c7134d89b0c7188051ac09afc6c0499dc2b09aec1c027b238cd750995c71890013d809c9,0xb0825a4deeb726f3137789bac4dce26e3136f89b5c1e143e00cff101e4c025a17e136d809b5c200c6c025a1a1e7182e0f0600a1f08063611b0dde4d8e35ea135,0xa89ffbbff44bc4341271b24622d0c02630223938b8270f13c1e9c1b032d27135b8223fe4e1626e3006048e0270f21079b5aa3e4e160c9b7c138389c0c4dfe26f,0x18151807bcff8139989cbc0fa60445a4e56b72727139189bac136d83c02a30048e271f0604c6270b0938f807b30b9385826e720c091c21a8837892f8fc9c6c6a,0x1f703c43bc01f8c1da91393a3f26f3091e03be36188f01df03ef8dab49d0c83272304dde3dc50c620f273700f78140bb4054644e7e42d62e4e7644e6e138c45a,0x680326361ff51de18fe200dbc08ef275b2a88043a97044e8609cac2e4e26113e4dee09d5cef275306518805d168050d89d3c1fb81e4e8e42b81fb89d2c227472,0x9c7c4df633e048e0c9d7c4ede170a23738a4780ef8091c104e0d825a3bedd47fac0247240350d2d0c276b13b389d8c4ebe4060f06b709d1c058e09cdd5f09c6c,0xedff9ae3f02471a138780a6c4dfe27e7cdfee91e03be02470103adf52d0c9d8c85cd0a27021ffa92e106e4017183c422d1de025bc0f275f2271277704ee67fc,0xd4b4077c53808b812272f2b44e2ed60386270319f127671b0c42e05158123841fbd825a3bedd01f0273b0704408ef00fdc9dec048e03c9d8c040e39254e902a3,0x796889e2c184ed6170a2f201df67c9e1c6cdc274b23ea6b15a9701df04f06024704efe278421bd96869008ef01df5437fb84f01df012384781e4ece02873bc27,0xeb793c785c018b2031fc12ba1d89f92e91e03be4048e27842fbd96863faa820a5c371fd2ba1da4fc7de5fdc0f276b215c02ec4e7e27331383873e6ff7407dbc7,0x16f11734062c040]) (by decide+kernel)
def stopd8_49:=stops 48 [0xf28bf19d945f84945d820928fb199945f02199947f149822fd94c117e2ff68bf17f19d2fc5fc1043ec114147f822918ff2408a1fec01143fc114447fae0450ff,0x22517e32517f8ab28bf2931fca4e517f8a728bfc51945fe27ca2fc14a147f920528ff9421a5f95dca2fc21e517f287acbf0e5945f865ca2fed4a2fe50f897e1a,0x33e517f28517f2a317e4a517ec2517f29317fc2517e8a517f29517eba517e6a517e3a517f29a17f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 873 2532 [0x8cd4c83c587fc28fd50a194207c2e14760077c83361cf68a15040d8d8d3483c38a837fc28dc048e0328102e1700a335bc5c018b0581438a8fb79b0c11740316,0x5c059ac801e3079681ccc3a8a5c2808811de1c077f1b08fc51e07ba6e90838aa0870c661d4470d35d4cf93d441a22d028129819710e140db4620050c6c03e4c2,0x56e28cb8222e0181bdb96718923052138c362e22de0f060c0bdc11820f060050d6e058e170c7f0e2388e305c4059bc06360078c3f85508d82eaa1bcdde50ce30,0xe21d342b1740143b3e916a4b8810c28917f6e91e056e2d1de9ffbb51f86b1742802070350d2dcf8725c4a802771b64c311c17047796813884204ffd4cf8291e0,0x2980f0e3606d192e0a47815b90ba2866c1fc6a0825a083f96ea0bcba12fedc12d1de2802ecae80f808811df9f58c970a2e151433605fdb8ef09f52d4022ea71d,0x4b711171fcb5042fcb4e30dcdd45710e83438412e85501dfd6a44f05c11021196db9bb748f02b7238c10b45c364e83828d752da86d5384c1e2c267c33608b3e1,0x5fdba47815b8b477a67bb40166562e350081c2a86e7c0bdc1192f098028645a200aec6c4705ea08ef2d02710ef116867c28725d23c0add0988a310b8013b80dd,0xba9c11023bf3e8031f0056e15ad6063e970a2e14464ea1b031f05b92e0056e1de13ea5a8045d4e3bc4200adc2e8028767ea274c0143549712d040d9513a384f4,0x834589c4a1ba9683c3913db80a11154402e1192e538ae33c764ba47815b90b93dd3b701470fe221182f5041fcb6a2a88014716ea0bcb80897f6e5825a3bc5008,0x1238094cf943689e3f881a4c5a88b6dc48f7084c9e60d1e0078b13a379f2d5acd8a67bb01768c02b708e00a18b33e50593239]) (by decide+kernel)
def stopd8_50:=stops 48 [0x9610fb056821f60820f89f61ae0821f60867421f6b810cc9fe0866471fe1ca08664ff199b45f82199b47f8ce8cc97e0866421f60995cbf94a0bf9d28bf95f0bf,0x5f8208b2ec132c97e082283ee702087d8209f0fb0cf0410fb041051f6082463ec902087db00410fb0410434fb2bb0410fb0410e10fb04107acfb0e50410fb041,0x27172fc35fe16e1ae30b77151fd974117e1ae0be1ee1aec011ee1ae0931fe1ae3011ee1ae08434ff04e2a5f8ce84397e19633a5f86b8ce96e1ae08674f704cb6,0x131045d8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 802 2569 [0xd4420ff0d01e09825381941fc420072c3180d360b746f3e5a91b015505c9c4a67c368051c3f881a5c5a88b445bb74056e16b0a89ee22d8a044631138884080ba,0x50ecfab781038a083cf8af316770143901e08e1b5008dc010389c438bf30253079f02a30b398081cc73420e143271068046e4013383cd61a6cdc04c0b1cabe6,0xd8aa07c3f72a010b01b185c369ce7afee140b1c083361b9f043885c0b1c680306363fe19ee6b8058e280b820aa066c719e7cd42e1bc28163abe06cd41e7d16de,0x57cd037af511bc232df5fdd4fe058e4f33d7f710ba0cd867c0b1c01b1842007183dc0b1c16be14da802ce0c35fdc00b1c2e50d940dce79f002c71bd0b9a00ed8,0x2be85054173e83366b7c081f0ad7f702c70b866ebe7b9ae5002c701500abb3e026c0c0b1cea4a7cc206c50055c68058e5afee1a80cd8b840babe235fdc281639,0x484d2d00ca4f9308cd755f34023b5bd4d70d2bf69816382c45db97dc09ac3186a0a058eafdba02c71442065e281e585b9a5816386fd26ce4baf2ab308232d7f7,0xc6075128fae7451704c03f703cd668761f9ac11ff359a1f72a8da9ee6f53182e2ff94d178c36d730209c319ec230060c192e91f58ff86ea09cccb6dc038c9ff0,0x4c038320e28fc5cd3e74016656b5870d379f0010b065027a8810e20d0e2108b43f742ae0285d82e0208688072ee7407c0410d0c041a86f25e0a13f04281affb,0x4f77fea3f97a28e9a718e3308370613946212462108b43a8aa2103788227e2b07fcd1110461bc71a8836a5a1c3998461ccd1ac631036e0947c402f9f1008580f,0x106a1bc97c7e3a6d]) (by decide+kernel)
def stopd8_51:=stops 48 [0xb47b82b428f7056931fe0ad2a3fcd02b47f82b4d0f70568434ff087b45f82b43d67f865da2fc1065da3fca14117e08e24bf7171fed0f896e0ad0f89eecca08bf,0x29761961265e86584997ee323f820cb1c7f86584395e1ca19657872820cb3bc10658439de08314bb0419618a7d820cb0933f4138c97e0ad283fe702b47f86782,0xff0871eb2bc10438f59de76608b73b1045b85c822ec162b97e1ca0941de1ca0931fe1ca6811de1ca08434ff04cbe5f022532f8112997e19638bf181965f86586,0x4387ac]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 843 2606 [0xd008cc91f58ff8303247ccf96c0ccdd0807187fea210350d2d0c53465a806a1bc97d4b747136ffa1d82647c02a3069bfe68c62042085323e1a262e2408405017,0x31ff0d17cf80650280ba7feecd61a02802ecae80f870410dcfe7e5e06c651f34bee21effdd86d40397008ab801ef833e194299f3b9a5ee91a87626b33e8ee680,0x591f94c2c0f0d2a0415b9bc2d0e668edff9ae3f48736ca5ec97d993eae601c647b8a3588dbfe6e7c41e0980858cf87a8f92620340d3cf87a11a1c42846e5e099,0x9bc8de2498502c7010cd01cb8e32566107e08c408059c0616a1bca0266ea00b38553dd008be2d441a31880f45b6e21087784261d1ee51868ca65cf96533dca,0x8261a203e08045f1429e5196867c09bc1c570117c1a0a40aa2175ce2a94fee161f2ff24d297421f0d8a40096171e72a04c103e18739268045f07d40fa0f70408,0xc567c7597fb3cc13741f485e5e173e2114e5a18045e422d60907d2179782f66cf88453969b81f51f113dd108a72d0c041069e007be0e0a03e231e01ef8420dc7,0x3ef9f0d8a73f81e0987383a61c4845c0f9bcfa364fe1940fea205046201742cf3041b21fc45021d67c759b679820d87787e2a85421f176798117954a7002ec07,0xda666aa94fee02835a66b194730d59868a3100cb90780edaa7b85102f98803b610f80bc61ba3984218325d07c5ad58704a72d78c36094e5a1d4423c3836eaa08,0x8f9a032e403510bd502097f70115c045f032650f9c62401c61f704c43a79f0c3f04106f421f1767981a795477ee017603e3fe33cc0d3cf186c28660e9cc30507,0x33f2f1]) (by decide+kernel)
def stopd8_52:=stops 48 [0x4b925f843a82be704395e10ea8af3410e578438e2fc604397ee363f820875077ce0410e77820874c7f8208754779a0410e778208710d3ff16410439fe09c6cbf,0xbf041625f821421a7f828c21a7f920421a7fb00421a7f824421a7fae0421a7f821c21a7fc80421a7fb30822fec022ec162e97f8b608bf2bb0428ff2bb2408ff0,0x13810e3fc10e147b9a0438fd0f3045f820b52fc1348c7b90b822fc10c097e95208bf90c011ee08654bf180941ff386023fc90c047b8c0488fd343011fa082f4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 706 2635 [0x465a1cf7a81f8207850c9fca07a9fc3e50d660adcde67c10f409cfeb18800e323786988207ccf879a9f38b84607f3e20c28259fc73fee1188dea212462108b43,0x769f92e09683fdb8801c623e9087f0c230a4fe50293fd3ea25700fea21725d1b4210570117c050fd45703e2b0d38ca7a03e1c104373e1c402e53cd752a8d0a79,0x61c8014b083a65a6ae083313e6ecd778c37673085f068051c25749da7e31820fe5a11880daa83f8841871081541097a8ed01bf3f511ee26f1d99f5efce95d2,0xfb2680cb531ec9d4f7d712878250281a261182ee3f515333e258030e33e8d873f80c38cf88030e33e02160187080f4005da06625381a9fc819eb965ac67b0d63,0x2ae340e0d0ace2cc20ac2102e20da8804407c1a88561e503c6fa1d8053856078ff8df5afee3fe551b525d67fac7fc0339e5b2e01c64ff820434b40308c016f0f,0x45a1d441c43a144547c5c2728c4248c421168669a1f78ff5a8f9a51807062a0f2a1422601c6f7d717071fad1b2c4d7fee801c18055c53447bfeffc76cf299f40,0xa719f1da86a03c2ad7f7a8ea1d805385667c5d4068046659feb1ff06da48f8e968af3710038c3fe0840d434b43484817a809a08c36a81a8033601709ea3108,0x363ee9979f2e3ca58e926162ffe3f6f9a3b678ac02ccdf79261b927e9cc020c1076978ffd464dbe68ffc]) (by decide+kernel)
def stopd8_53:=stops 48 [0x42b25f9e3822ff802147ff02408ff045725fec045bd0045b8211d2fc20c116fa8116e083fcbf0465a5f02f05f02f05f9a05f0ff3408314fb042065f821ca0ff,0xbc50411760834cbdbc08bdbc08bf14d1fc10a697e76e3f823b72fc10a897e087d4bf058be5fb2a822fc111b97e085263fc1464c7f920498ff600931fe36208bf,0x4871fc124397e33e3f8cf822fc111797e3da08bf71f1fc138f97ee3a3fb8e822fc10a497e481283]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 939 2664 [0xf8acf8eb1d04dd07d217978e8845396860117908b58241f485e5e3a2114e5a6e07d47cd1d108a72d0cf743ac8f8812a86f0e200f001670c64b88420050c0558c,0xfc55108df3554a737bff0f89adf2706a6accd8108e0f25d07c5ad58704a72d78c36094e5a1807e3a08361fc0f8acf93f59b74106c3bc3f1d022f2a94e005d80,0xfd5474d410cd5f3effc9789a24e08e9a33cf842b883911b946212462108b430fd2103e1c101af01a795476005d80f8ffa01af0cb87dff034f069cca73610960f,0x1bf3e021bcd7fc146f33ebdf9d2bd3a76cf25c12d07fb710038c47d21210bf8623c0e0c8740f5c3fe8f4dde7c073c01c1811ff3de401cf0e99f3cf842d88290,0x7fc8e680f29c754c792cc39afeeea04a70c0537e03c9e61182ee3f50a66203d54114fe8033f20147095e9d3b678c6083f96846203681fc420c38840aa084b8ed,0xffd07d0694e992310845a1a052139c043429cf00613946212462108b4310aa08253960d4210ff88d821ff08c407d014e58030e2102aa0667c8190401d4600b78,0x46a1a6ca78d50d414e193ff0fa194cd127123a12ff215b29df3ff41f41a80a76cadcf94eb96a69ff87c5c27aff9ebfb81f10ee7cda818208c110f9b5154b7ee,0xe21f1d36a7bbff03e874d38cc79843b830e2313cfbff0f9ae8938264cf3e0439bf661c7440a453ce1a881127e66cb8265ccd810de0f40a09f9828140539e0de7,0x667fe6613b462108b4318c4829eb06f3a105c0fe3c10839ce53d60c788ff82203e09ee0898faa1768c472d378fd07ba210219aee9cecc29e314eba7661c4119e,0x49c4d9686b48f16b11a4ccf9c11046853f600ca7dc1a2aa00b785ffa9b99a25b3dd684d44e67c4c1c8b7594f98a7bc7b9ae00718478b802de1ff9ad2366e6aa0,0x41bd29998896c34]) (by decide+kernel)
def stopd8_54:=stops 48 [0xc117e4ca08bf7231fc139197ee423fb90822fc115397e3be08bf042ae5e84e822f4274117e6fa3f8237d2fc96c7f044b65f8221b2fc10a5077ce0428efdc08bf,0xc42fc8b6217ebc210bf0c32b12fc4d4117e9123f824892fdc947f725045f821792fcf022ec324117e60e3f823072fc36c7f041b65f821832f814c2f814c2fc63,0x630c42fe204147fc40918ff251021fec22043fcc6c217f10a043ec99e217e22310bf193885f861]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 951 2686 [0x422d0d02897988d3167ce088234280613946212462108b43319e2cd3b979e2cc34d1343fe5319e2cc52f3c599427359a601c1908111e0b870a1bce845ac3869b,0xfe5e0e1cd23c038c02986f3a00b32b4044e0e1a6c4021625e28dc59a409878042c897a0d14bdd5b9f05029098b3a8291a16e024bc3563cfbf44bd133334a9188,0x87fc46303f111fb71a81fb462b774422d862119873040157a5e78731008592100a1db73de79f4110ef70e3a082084a208092f3c399a00a5813de66c088307a8,0x22d96864e8013b20f8b5ab4027668c0d081fcb4014b1462b774422d9686203ddc3987e80f599f1ffc39820986807e805c7fc44f48f8d443ff5043f35d148f862,0x362108b431c662109398decf9c107d28f85106214267312f6605d610f849cc759bbd981758778a9884d672f459dfcc04ec07d12b397eb57f3013b00a59632dc4,0xf0673fa03e4bc17b704c5c029603e2bde5fac2cfe0071857b8297adcf846212fe616e082e207c773eadc4283e06f39787e0cfff8eb30fa0b2fd65fe5401c678c,0x6f50378c509a05ae1f359cbd2668474038c02961b66eb30fa25e72fd6aff751ae029658cb70fd982111e0c0de607d47c34c379c1be6ae90b5abf6203e6c107c5,0x8100a78f63a11f802c6f564dd210715410c3820d4023720d116f385f63a204c341b661c400a5846cf4770d4217871d67504d71ff1468500c154014b0bc2312a9,0xd73a2ff011004fe13fec755b93c037f73a7c27d4b409fdce27c415091ad7b740a291e04fe037f3b531ec82b53e13f9d47fad0815437d81bf9d0e089f2d5ce210,0x8eba2071f4fa936f50206dec0530055deac828205c1ec06bc7ad2086a5810b70130e249f0069c91465b87b00bdc2fe27c328c111681bd7e0dba4ec7dba025a27,0x238e9ec384e8037f0465b1ecfa5204119be222dc3f7e9c8103e037f15f41db8353d]) (by decide+kernel)
def stopd8_55:=stops 48 [0xd0918f7727085fc4505fce885fc4f85f867c42fe20a2fe2462fc9442fd8442fe2262fe22a2fcd442fe2342fc6442ff19e217e6363fc431b2ff196217f1318cbf,0xacbf19308a0ef433085fb948ef8da3f86184507fce0c3087f867861843dc9061843dca1c217e10dbcbf1110c32ff1ac7f22df85bb938ff8d210bf22d09f0f722,0x133848c7f93392087f933b0087fa1a842fc445415f38444af111185fb958fe2221141df3844421de22213e1fe11c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 877 2701 [0x408550df606fe742310179c4518abf2db749da7fcf6e3c409e8c62b6a5ba4e89f2d009fc8dd006fe06a27c231082315b95568c62b400dfc00f790813faa7b0b7,0x5fc6bf551013f85ad58ef3885037f053d8096a40227c09fc71825a0ae70445a27fd8e846739ec422d13e8a2380a47813f80dfcedcc7b2082b53e13f9d005995a,0xaf8c621b44fd4027f0351d29ecd3113e5b1fca0055c4e52dea5a00ab913db8035e47b751e92be87622d12dcaf8723f91afcb6519ec7523c09fc80dfc4f116dba,0x1412db75fc0bbc04fe16b0408fbc83257d0ac02cc7bac6138177902382fe51d04a7b11c032f16a22db7123dc4223f94210df275edd2d5aedc037f23f20a1db3c,0x876a2053465a21186aa8810805c42208b93d4014f02422358bac6237a8842108b43a88023b54475edda805de10856e02aa01bf89d7f28eaf75f9682013f8026b,0x4221a72600ab8b5056bfb88a1a08087eed083896b1be017d88ffb927b48fac014f005f62dd4cdd23c038c9090715434302fb009ac3573a2ff0104343dd44088,0xc5ac445a1a408101630a1110ed46704110eaa68f39cf751f34a300fcc162051345d4779d7b807e629ce518065e42416fee5046fa00157007e690e47dd97feec1,0x17f80821bee9e5a08802b35448421a96e011d8a844a3009acb9c105bfbf391fa9ed3a3188b40dc408400566100d4b7551011d842f8a44aff151f3401631b8abf,0x547680dfdd437f7d71409ed3aec38351da74051c1cf8e456e01c651f3402d71b895d2769f805ae2d0ebf08c671d008ec5a9ffc771eb9d9c135868c663d]) (by decide+kernel)
def stopd8_56:=stops 48 [0xf841842df5042dc3fc217e6827c3fc208197f8e268bf08d231ee42e10bf181085f8c08a0ff9c3021fe486043dcd0c087e85e842fc205897f8de10bf2670828ff,0x5f8a4842fdcb47f72d085f9208a0efbc10bdbc10bf151085f8e58fe39610bf083ea5f842372fd78c217e105263fc2464c7f920898ff601131fe36210bf159085,0x13a10bd09d085f90d842fd18c7f463085f8414a0ef9c1051de3c210bbdc10bf22f085f9ca8fe72a10bf1ed08]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 957 1727 [0xfd23d85516a82b5fdc454c60d044029ced083892b1be017d88f94f6b3fd600a7802fb169cf3748f00e324241c550d0c0bec284067e110815410371be206e3bec,0xb8c6237a8842108b432a8f00a8f9a51808ae0aa7ce8553611ee551612a971549bd8ee3c2a8f08bff42202ae06f8022b8858c252776844221a151d801570208b,0xd28825382086951f81be21144aff151f3401631b8abfc5ac445a1a408101636b23e20486311681b8810800acc11890ea0da8907e02e47ea00d784230d5510210,0xa3838515b8071947cd2bf3712bd3a76cf04b434028e55f87e2840800d784974c473e00bb5fe029e281a78011708bfc400a78407ca90c080d7802ecaa37c49c10,0x70d429462f684415fe2e11851006b182118508c0ebd95f6f8fb8e88029e47b2aa702ef1feea7beb8a1053aecaa8c7ba8ec5d8f87005dc83951484090d4033f00,0xab8a311433b9c121141101a68c41ec0157014388dea2108422d0caabc1a2aa5b0410de71bfd143191386940aaacad400ab8f7ce5ff50d45034d188a18c1ec015,0xd42a391faf6e9b8d445a2a821e3d0222ffa88e339c05ea15478a1ac095578e71d95358a1ac0845fe86a227051cd2955989e2e74ffeff48d286701525bd8cac80,0xa101af5434a1cc86d1c069a3107b1bf51068da1811bd44211686556ed668a28c402227471bfecb67a1b5116eb00fcc5e70520a1cc1a081b462f637ea0820440b,0x5e3d8284287f5411010da96e02478a1ec050f6135c2ab773a0053c557e014fc50ee2abb542877139aeb5f387b8088287320d1b43023701414398d00c115d5173,0xd06944380a94d6e32d3eea3f97869443b9d08071834a1fc86d6c0880d34620f60197aa0dab81068da7811bd455108b43040414224bc400bb8346d2c97bab5006,0x125e8d2ac70286d7c55865efbf44b]) (by decide+kernel)
def stopd8_57:=stops 48 [0xf0b12fc4d4217e2f210bf7311fdcc4217e78217619210bf183085f4c085f4c085f9548fe55210bf18f085f932842fca9c217ee5e3fb97842fc77c217e34e10bb,0x8b3112fc2c5417f382c4bf0b10992fc2c7217e802c4bf0b14c5ff00b12fd105897e162a8bf5c1625f9a0b12ff1d42c4bf4371fd0dc2c4bfc730b12fcbfc7f2f,0x7008b2fd104597e116a8bf5c1165f9a08b2fc22f1fcbfc7d1fc22f1ecbf7331fc22dcccbfc791fc22f1dcbf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 929 1337 [0x4f6511e28c4201f8bc7c443836c628c56ee8462a821d41005dc08890c607e2e4f1fa851160e1445839ae4bc4143f8388346d3c023ae0282a6f143f8d02a57143,0x5455154b65a18bff97f8af797eb04ab2c718809acbd885126482ffb7978edbbffa1b6754500096f7b4026b7b18c45fe513e08c5ec28930adc51ec4a23c07e874,0xabb037f821fa5e55262897080bb86310809d8ab3d6e087e005dc5fe82a734bf5a2897009d954b65a1938218c4846dcd51002ee18c4202761b6b5bba6eaa6b011,0x5fac0f944f8bfc12a5f54114ef075009ac8bfc547d1ffca27c86ddc064f68c10038dec409ac037f8024d82a97017584a26c57e37f8153b875fb944d80bac27c2,0xd34620f6011d806dec31884018c60802ee10bc6312a96e22abf201d7bfc0c8d2f2a9f055ae00e3144f96b80bb8a31156986dad6e064635c2a871541aff4153fa,0xe38d48f8818c6552465a6cf7a82aa5b09c4502ac067c8e00df8b65c472adb201bf01158421d366dbbc60bdbaa51b3680bfb5882310037ea8cb40d883f10dbf80,0xe3ab0dd41b8f08478dc38d8ee55be418096a048f818844b41b8b017d8e786ea156d81b8309ac2325c4b410378e118233cb4e30dcdd45710ed1934f4318ad2a8d,0x8c0ca3052461b9c62a86e83605f614222a880339f506e5c09ae7b9b41a39e0a28c52e08b50372637f3c4098e041604f797042200cd8ab8c8e05f62d39f4f135,0xa0a2323e89d1d08054c1a013b8b434268c8fdba8ff5a100df834030a2a446b38c00936380456115758432702fb236221b9b517255ce04b4082dcf42f71358212,0x171b8307079d08086fb0428fd462006ddce0187102b820d111f18c0fd0806cc1a01846338e86a465bc7c34d6035638c10e2e748e0356f60adf4b608ae3f5106d,0x2a91f88157f8a33bf0410e2170115b829ffbb10066c055f60d04a7484221a2e037465ec012c370e1dc141c0d06888f957b805cabcc13cabbc06373e4688420]) (by decide+kernel)
def stopd8_58:=stops 48 [0x1ef2100c3dc25c770bd5057ce0bd2be105e97e17b90af4017a5785e87c97e16617a5f85eaa2bcd05e95f202f4b766d1ff70ff9023f845a82fe704597e11698bf,0xb70b9185f8c0ff2fc404617f9063f8c32d2f86782f86782fcd0c0f93f42ccd0c3f498c616e4c66861ee30314bf182065fc818a0f71379030f79030264f791086,0x3812187b84f8c2ff2147f185725f920b3187b8c1752fdcd4616f086223fc2cc6223f680c2dc609497e30474bfd430]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 858 2752 [0x6e3c437c01d3068462ba5799466b5510814859e2b8682299e26cb435d3ca32d0b7a8876919df94173da2c8f8150ae1c416e1c43b3bf48cf60dba8fc7625bf7e8,0x84b58715c75d4575055c406cc50d0aa1005ce040049815c569be500935442ba890822045620089c090a670fd08de3ad59ec9747362b15c7728175a422b8ac6f8,0x2e2025158840898036602852d0549c4ac92f6cc21310ca9f677f95f84a2965ab2cd2ba5963ba8ae53d296213e6b5e65a7d45ac11f50456098f42215be1c400db,0xc50a31e6b040503d5aa828bfd0700e5c1ce0820df6118801370464b8208b4d871083263b286a461456318a992e0864c76518908a2b00a71436a0a0454d00db8b,0x1ace7a0502074029c25b9822d6ac97895d2d0758283424bc7fc974b439ac344ff65d10d6839ce3a204a012608c0fc766f1d0e00499081bd588414d018f211106,0x3c4ff59a2cf051b63986b05ce2088f3041a0d4fea41ff240cd609330141887f72b1d07f926c4b75aa822b05c15e62102107fe903358e94f0074c2ba8813a9666,0x62b9aca3b0288769e22012646a433c56ea359e27e0336562e9acf0509959d619800cda3f0fd005d95c15662e0d40e83448424775168291a9e21d11ad0210290b,0xb30a0d0101a8ae2ec5d989009dfcba04110e8225188b50a0e7041da402ae074a0298ac760501002270816a81008024f834a3177e958a111001138d39e016615,0x6826b1e20157219e37c05bc9d971e80]) (by decide+kernel)
def stopd8_59:=stops 48 [0x30fb13f185b89fa0187b8c0932fd11c7f182ee5f92181f27b9978c2ff21c7f1824e5f0c1672f890c4c7bc21898df1b1185f9e48c2dec0c2fc60ac97e78e30bf,0x9b8c2dc611497f9163f9218a0e76c3b92181327bc218a0df250861ee3023caf1811e5fa5b8c2bc8c4616e30254bf20d1fc614617f9123f8c1472fc9201873c24,0x26a30bfc8d1fc60bc97e78617678617e30aacbd0c9185e8648c2fca647f183065f0c985f0c985fb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 997 1775 [0x48e7a0761a085072a8760825684d481da11106c2bbf63c456802ccbdf7e5b4af4e1c477e21ff8214f629818bb12e782832fd050f1d882f3c480434232a83823b,0xa9df8ea0af5c20ae7c0e88ac6c203bf77eb9e15e98551d044098e08a6efce795e38c7802ae1d02bcf0257960d40577e0176915e3b1e08abd3bb02bc302246ae7,0x6cc00e984d600cbaa2006ac1c2b1f0461b23e0880d43446ea20d1168bd4c4d257be042100d59a30055c518df02bdb0a560257ae10af4c057b61d35868c621d,0x1d30842d60311c9cf1d9c6234af8d51da8f80e98c7a105057ce34441388af7c4bcaf12449203662be30ec42154046b2a7a04213f67ab744106a1a2225e648964,0xc2bf30277e0253842b23202f30a978fc402f3234f60ae788afbc814057d600a70025844af0c2575646f01b715c1807bfe784609ac15ce8553d8ad023ac110ac0,0x561f95e380187057e60157015ff9082bef0036e1a85716a9dfd4473c4005be2bfb1462115fb8aa0402005be0d58c40a00fecb59df82be7887577e2b001b71a73,0x58976c47ae232b10bd8475bc8a814b7e2092c1f160d90582e01d31a5826d6581e0442064e02c0b095476318916038efc56812a8ec41b50b01c57c62c03015fb8,0xd421420055e40869cf08c43b1469ed54e7a3bfa9cf39d16038122a8f22987058465517895104803a62c2b16139d961182c0b22bff15f382bcf05766482983134,0x30460ab2a934bca62de96c2b270958560e1013479d92f2c371619916178b41d600e980024ca9e21483489a3c4bcabc4a87e4b438ec34a3a21e5a1ad02ac4efc5,0xed6b567b1177ac456088a6d215446b41a08df96dd8565601f622b36318ad154d8298f12f2af138f0fcbb115818575116eb04ec75ab2a9709b456160d673c01d,0x6b96c2b330958587e1013499d8258765ee488a4abac0eb0074c77e22358680d58aa7c14c99d03cb61597aa1587838560601d6b1c28289819ad5a058e8aeea275,0x4608ec340acdc0014ef6021a1e01264918ec5e1613842a8ede30074c977e1182acb11d2f2c43]) (by decide+kernel)
def stopd8_60:=stops 48 [0x39e46e2dcd14779011e57b398ff20254bf6711fd014a9779363fc88498df2954c5fe4c8ff22c17f92e3fe4a8ff9263fe488fe97230bfc8f1fc854616e2f630bf,0xd0f748d1cd0f7217345790b8e2dc713096e6fe3de508ff084c4bbc9f1fc4c5317fc04c4bf54d1fd52c7f1811cd0f73bb1cd0f76771fd9d47fa03be4e8ff20528,0x58685f84fb42fc734507b89b8e687b8e681327bc21cd0f74039a1ee12ed0b748f1c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 525 2826 [0x230042c83773da00187550811d0441d0455158709cf401a70639e803161026b159df863fda39e902b5ab41dfabae7a1100a0d08c15fb026be7653bf154551dd4,0x10a59110035e04ddc3180a6e3d405be5198a7304400c38f441040f401260578ee0788af328c56318350061c2bc1071d0482c4b08010b07120042c3aaa22c4b08,0x104677e11836eaa059999e6b1da8165e6791f1d531858aeaf88908630b14d5fa89b304f98462142221da881110ea775102b6ff3a10449996278d42220da10220,0x1635abe63d0d401af0ac158a1c704412b4035e42a8852e9025751266df3442246a015ff09bd853465a2b0d2c6320b19c21b50b18c20439c2c5f08d70e24058b6,0xc118bb37651882c7f0ad4b8870b1ec20d2c77545f980c38a315461980d98041020408f2e27e2cf05057c4b1cc58de2c6b2b1162b8b14c68ed44283858deafac6,0x8b17d5108efc3da053b846231cb16cffea77f535c25d071666eda306a2dcc0ab]) (by decide+kernel)
def stopd8_61:=stops 48 [0xbf0b5545f9a0b52ff2ac2d4bf7391fc2d5ce4bfca90b52fcca47f0b53292ff29c7fca51fc9345073847b42bc255a17e9223fe518fe24ed0be167685f426898df,0xcd2fc335317e19aa8bf3419a5f866e5a97f9663f866e5897ee763f866b9d97e19b95e5fe568fe19a7265f85aa82fe705a97e16a1325f85ae42fd005a97e16a98,0x6871309ee38314bf1c2065f879a82be707995f083ccbf0f3c857a00f32bf2e47f0f30b32ff2dc7f0cd505fce0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 827 2848 [0x88c416a025300c5805fc6b422033e7500dfa3e918843b014c473ea21dea274cd746c39e7a091ea004c029c2699ac746a210874410876a0e3c266b89e94de3188,0xb445215e08042e358b1d0a55031aa15e71881004a62aad1021c41ee1394062c8e037e0b798e6a58121cb438281b624e2280d58a380dfad3d019f00c5801bf11f,0x8711544018206fcceabc4d7f775064f11688678af4037de4853478df59d1dca83012d1022bd0210923ba5a0d3d6382bc75020d441c578846e0db8f1027a3194f,0xa01824047611ac38855e5a00126008cc22a0c9c742abcb47681bf701358a096810595e81f71d61c7751208c0ea21579680a28c37a886d15f515437415d045796,0x104088019754447c233dcd691ab18aa223e89d1d0202a60081c1a5a188043882dc27006ac91c02f702b7d2d8009615c7ea1a16ac62111fb751feb050a006fc91,0x21ff8021606dea3a083603561beb0ee0505028350751d42eca1a8a743a901a214242b89460a8fc5201b754010b083163c0410d58c56e47c142801b324680618f,0xe1182aa0a01a896b15c415d102aa6ba835102ae8742315d0466b28c4212562670a782200acd53dc10ed2304a874a947c0a8570e22edc38295e9c230547faea8a,0x1cf515a101af1ac9b9b7c0fc026f0805d95ea5a608ec678072e0d404de12003975402b32a828b454f0124c1a0840056608c671d008ec5e3f5a1d8135832a4ac]) (by decide+kernel)
def stopd8_62:=stops 48 [0x8f7848071f63824cbf1c2ee5fad38fe385263de10e4c6f8d88e2fec0e2fc564717e1663851ee2ea38bfd438b70b91c5f87f8e2fcd0e147bc23438ff0b33438fd,0x7bee1c5bb6145b8e141327bc21ca0df843851ee3823caf1c11e5fa5b8e2bc8c4716e38254bf20f1fc70ac8739098e2dc614717e28e38bfcbb1fd00e1473a01c2,0x3c38bf0c91c5e8648e2fc60c717d30717d30717e7023f8e2292ff2f47f1c2941ce385283de70e147389b8e14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 948 2867 [0x2476fb3c4fc34384b30d600cbaa0e0190dfd831310805019aea0dff9206fec02c611418a2d10807582118f08c5510ad003a6d66b041bc128ae3a5043b1a781e8,0x18700858703c500830e0392bd398988521ff8802164062eea0e0580b5c1a0e0395e2832fc45a0416014af1be098ad033c042324e6df0a845188049f02b344081,0x405f34032e0a05042100d59a3006cc0d445a8019709c381358f6fd48b980b7814c3891563c7684061caf57176021612bd19f38c420e08eca63d0ac02cc1a7b10,0x75814d6082726578ec23121028b4d62120442b03413a8ec5663d1a209c124c65cc028b844e3c08721660366344718351201d36b28ec108154046b2a78704e2c2,0x8141014029c0096288800c394a67b301b702021657a13f41a4e0ab6139b0801d36b1d86826ad02109fa0d66b3c054f089cb84fc34358014e009bc99eec560854,0x5e202816f8a31144215440283402df2c62569084d602164afa884a2af15800db8d15e510030e115e2433011701798010b00c395e22b00b30681e05e6010b2157,0x50509fa46b3d5c7237d09cfaa30dd6810a39c859871d94620130042c2b41c4aa3b08c2c26298ad5a61a6df6787113006dc1a6b0de44cc06dc09334080085aa21,0xa41c728048f0274e04518243cd932ddd446ba821c48074daca30b4083824b67e5d93829f84e8c0803a6d6877513fa8900e9b58f3a1083ed20497421c131b0dd6,0x5a4925e383e010fc276e1d868e0d8744ebd4f0506284095a03aea204fe6ed013591c52ac978e0b90845a0416009ac84eac2402de10085aa2a8802af002164e9,0xb1135881358e29052b12a38a4026b09dd8a09d7921066228cc75d476ac4126c8e2948b30d62bd930e2b428e3969a449794043f22bb04de62b43992f11683ad53,0x5a60085816b0323072cba8e7958e0e1390e0d8459d44b98713e60280cd6814ad14288708c50a08b58b]) (by decide+kernel)
def stopd8_63:=stops 48 [0xb2ed5447f5c6840cef28b1032f971259a3bd71a0a93bc92c2a4be345aa4f8e79a27dcf4716e97238bfcc11fc5ec717e26a38bf1791c5fe5f8fe3893cb73c38bb,0xf2632c32dcd20093e7fe689f0c5f85fa00c52ee906297618a98bfe018a5f862e6297f9863fae3418a7792686297eb8d0659de6824cbd341265fae34516779a34,0x49a5e64f9a1752bcd11497a688a4bf846911de6b616f40d16eb8d1629de58a4c25b9bf9a2ecd6e2f4d6e2ff31c7f5c68b0ce]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 513 2854 [0x3b0e0aa828768009316958471887611884a31d885f51dab146a0155c227867750dd65a4e48042c0ad0a2d5b2fd2ec45aae00c8c84efc2096658565aa6040a0eb,0x59c202d73009b425ade010b58c216af905ad6d788672d6708b58c219c0b57c2bd441c4026abd073581d2b409ac042c95f8f19c042c25796978010b08344118aa,0x6c7aa082208c5ce05b16142216c39080f885611870c8710032e0e16c18385afec72d7b009c646bcdab96bd81a8aa338874307c22d770865d0809b83618fa4a4b,0xa09ee200e5c86313388418f0e191002ce47b88072e0d047ffa9ee9e819fffa420b65c919ffc40ac7808adc63116c7b9c39ce7aad80868845b260139d0dfebd81,0xbd4744202daf14621715c4018f1acb68c0a158855358ad08104140ae215eb0145196d7cb6ac216cf842d9b085b4e05681400c78b68c05b3e55133816cd857a8a,0x542dbf63c422141c1008ec37f510df8811ffc2310067e41c2dbb04616db80b6cc6f08c745715a]) (by decide+kernel)
def stopd8_64:=stops 48 [0xd70d79a3bd71a0993bd7423477aea468ef48379a4857ae345ee77ae345ea7797b97a93e36268af135345e89a9a2fda04d17e49a16668df24d5c68ef5c68bccef,0xbcd0d296e46268b73412a5f8ee8fe44e3f9139a2fc3c4d17a682b4bfccd1ff32c7f73f1fdcfcd17e6849cbe342ce5f423498dfb068bf09f345fe648feb8d7c3b,0x4ca68bfcd51ff34c7f342ae5e84e9a2f4274d17f9a23fba08fe685a4af4a51ff33c7f0e3345e9a08f2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 572 2928 [0x33439a4598ae6f296585f7961c288112e118502a0481069ab98f158834422d87100476116c630442842378aa7a67ff38c418f3da0e37e719ce152ba550a05420,0x4c2cde2fa82e89d42852d054f0cc29341cd813e94a1dbb0eb990e15914b2cb56581cd8ae965e3ce710e909ca7698e264b3049e667300e6c8de62b4088740ee68,0xfffa6fea3a210462c7881455079c4df8845ec4c7aa9ffc4ce2b08c58f42fcc4804ffe12e3a035041178462262b8c624718a998f40838864c5728c48a05158d45,0x9230a08163fd66f15c13114668f44c30e61bc7ffb7e0886a1bd037ea3348c408740aa8ac40855109028567ff1d4208c7442738cba012ba47ff823a2a7881df99,0x16d0460823a37e1c4119fff1f50063c73a10c60823a37e85398a26280041ca733ffa16fc018f0285621540117738030e405e667a9747a562d67b0537f8f15310,0x10ac400c7933aa88a319c41215440888115884215a39eaead88ac48110ac10805]) (by decide+kernel)
def stopd8_65:=stops 48 [0x2f05f784c5f059f82fbc67297de338cbece1f05f78cdf2fbc66e97de336cbef085a5f7829f2fa9782fd0b47f4ad345eba19a2f4d1e897f9b23fe6b8fe43268bf,0x8feb823caf5c34a5bae0952fe10809762039da5fe758fe20253e5f880d22ed7424c6f880a62ff3a47f5d60bfce71fe919697de3e17c35fe0bef01325f42f05f5,0x1721965f85ce7b97f9ea3f85c98997f483fcbf5531ff3cc7fcf11fd70b495f9de3fb42]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 555 594 [0xbb88924a72039a85cc6d68562538c478b7da518aa225e204381aa9ac4118e3c94b4f442b451886310ad0ed2050ad26fc141d2841c4810df90748280f74128fd4,0xd497378b9ac21d242b1174a2249372da48c5516b171e870acb99c21e330ea01728cb5038f208265a39ae1f0941c1787e0a892603931cae8d6f71e4480e49780b,0x6338aa6b08c417438560914620ba0c05cfe15973b84b9ec3a2f0fea2104bc5aea0865ceea8e9739aa243a842f1146226070da4a11124865a1182f1cb940e3c90,0x842b75124885d2e14bd14e85d0c38ea68c0cd72e930827c642e77108c820ba4d51d0482e8f0884e4389109c8eaa88ba3c208c84e40cba2c7b107c646d9739924,0x827a2f0147a5d061785c9615c9a9ae5d3621192e4f23d2e7f45d208148b9ec3521192e4b01e85e5d3602e930ea178c6210624072ad14d8cba32b20350d15a918,0x24913b92ff46d441b0485ec480e55a2bdbdb20350436da8add021fd3af6f6c9c620e06aa6b15463e432cc5a21d41c48c788f6a20147a5d0e1214519697298408,0x47b2]) (by decide+kernel)
def stopd8_66:=stops 48 [0x65b84185996fab3f4b7d59f65bea0992df5422df507c96fa9316fc3516fa82ccb7d5b8b7d59f25bea7452df57c2df50d796ee8a3fc20b92ec2e5317fc02e4bf,0x3f893aa2f859d517d0952637c6c5515f61517e13ea8bf1755457a255f0ef1af44a8ef44a8264ef848951df4912a3bc20c264b7083845b84187c96e10698b7e01,0xa02525be818ffb0474b7a023a5bec3412de81a096fa023f8b4aa2bf3fc7f08f54578d2aa2dc255517e92a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 525 2983 [0xb51be86f9450ac046a204205216789feb3459e0a3650d618e3d2615946f8a28cd6118828ac12c71a8836a5a2b14ca85e51021ce1446b87120288233ff8460dba,0x4620a2006dc2b34c4a00d785e00d78108a2f0a828035e3d96a24096a00d790035e4217886311698ac1228c4145650d34c5146f88df05504a2140a37cf65a8908,0x7535c4087b4142314a64734fcce60176a9ffea6b84ba045612cc3885e1c619ab846208c4021c639e3c631966ae118aa1456a5c40a21596a30cc061c1c170639a,0x10a0129ce9fa667335d1b06fcf43d1dc341354c11d42f1042643343a2f041d094c8e6aa25511ec6932599accd71150813a8aa37e828acf60aa0825b94c8e68ce,0x10443b4f1027a118854f1d10ce08221da8854f1da88423a215d440877359aa89073d1598f04843b09fa6aa217d454c10df8bc77284614]) (by decide+kernel)
def stopd8_67:=stops 48 [0x6f41316f402ccb7a0b565bd044b2de87c2de80d796e8963fd08488f7a09765b908d02de86c2dc4a7e17e804a4bb1294c5f894e8397fa0a3f90889497fb04a4b7,0xd5117e4230911bfb1416e26fb0b7d81325bc2d85ba0d85bec4c5b859ec2de16c447ba5dec2dc847616f41416e26f40b7a1a165bd0d092de804c96f42116f4101,0x4434a5b918a22dd104a97e25a3f896a22fd104997a8824cbf0ad445fe868ff0912637ec222fca]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 552 3014 [0x6a08e888b1d58fa8e8221582803df07102e8418f43a20075caa243aa9e8bee90206728c42026193f8286746e017b8b4f55b41a20a21d04111c65b822b804061d,0x620a2b0e24518828aca1a298a28e8d42d474b5121d550446304f6ccf28ac78fc3b504f5ccf0474019b04620a2b04b1c4a3106d4b442b28aa00c3809340101aa1,0xd340014e4780e78a3a05006dc0406a895d1474b511411da7a1d0456039e0476011380080c20074c0908061c20066c049870a040608c01cf0ed3c458ed3d23114,0x30e144278f08e68319890227f13393f803362e3d00c38552532b998cc9fc38908061c5265b3a8020e18ca794023b2ba051474a30073c0193a9e8e315ca200e98,0x15c6a21cd1d334780c383de419fc041c08033628030e42010773ce532b9b4632608480f8205ea53c8f8684653c7457510030e74c866a7f54f467c38acf78f140,0xfd66200839037feb327f42020e0b019b0284104a2b001170a9fc041c6f29302f305736793f80c38041c2ac48012c1e2d73fa101070c61401072774586963fd65,0x9467a]) (by decide+kernel)
def stopd8_68:=stops 48 [0x2ea28af242ea5789aa22f44d5117e888a4bd444525f9e8a22ff4547f219445f932a22ff44c7f09d445e84ea22ff4447f442d257e878ffb9117bb9117e8823caf,0x7fe015a5ff02b72ff816397f48ae4bf0b3dc5fe8c8fe1663da5fe8b8fe1661a65e859de2f42cef17ecf23ff00b3146ff00b38c6ff0241666ff0601666f8978be,0xd1e13e5f84fb4697e8ca3f84fa3297e13e9365fe8f8ffc0614bf09f405de8e8fe93a3ff00932ff46c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 558 3049 [0x814ce1f8834019b022210822b0495d4670089c1a0ae0d47502857511ecc450041c20d27f31e00839022e8d62b0e204222b4339ac3438805372d4cbe6228020e,0xc498902e69d448b2c740b2cb2f5fd0b791014f429ff2318aa011daa6268551238cd4c4800cfc8125689fc420ec34393f80d4745750041c0b8210947c2312019b,0x4516c0029d504570d0f108cd621c4212b6a9e0113aa005d8551d044a350d114c5e98ac45b107e8129c343c4436410d04448931206f8aa1a63182e20b51050055,0x1c428ffe08139c65d1410c7eb8eb394633d44080410ed447ff14ba18c8fa408105c65d54477e22897143188b510addd1146200d547622042041e7a6014ea9ac3,0x13b004c5d0858f10a0a574ec1097110a0051c538ce2e05ee0147070455358aa0ff6b460ba40e178345a0fe08a17b62084b8226702e38065a5b4ae82bb0a0212e]) (by decide+kernel)
def stopd8_69:=stops 48 [0x48c7fe03c25ff0dc5fe908fed163ff01412ff85e2fc27c517e13f18bf2413e5fb009f2fcf047f09f3c12fc27da4cbf49909f2fc27d274bf09f31f2fc27da44bf,0x17f61017762917677e3fd83bf2fec34c97e94760bf4a11fec25097f60c84bfb0d2e5fa4fd82fec34a97e72e3fd83972fec18e97f48564bfd291ff49c7fd251ff,0xf98c98df241f298df601f298df1b1844fe978ffa5a3fe958ff60517f62317e4ac17ec2c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 717 3074 [0x87013a8a9eaa2167c4ce5a88b15c41974026b88184d2b82982e36ca8a2c7808a5d14104d663c131d8b96e0e19b1f3e498085803db257481cfa0c5d94388772e8,0x2024c2306dd2a84b30409ce32e85746b84d0df107e290ad79f46f7554a79ae210202e835ca63c4a67ca0a7e20de235202ae4235cb6293ba88421742a91f3a93f,0x8028e11696cdc4af4e9dbff2daafc061c18c6088230403551d8884838aa22d04029a32d28cd673a10846b28c1b740aa2042738cba0e2112611cd9e1a73a004c4,0x76b5c061c8116ca9d8099ed20458f10a0a574ec4fc408042c831044ce06b4e3fb0e08aa6b04550bf17fb6233d8e1b845a57e5bb7a74edff96c5ec3014ce05c7a,0x941006017615d6b80c39009ae204a95c14ea7b1b65408ee1b527f028171e1514e2053fa0d14410563c1301070ed8fecd3efc03db2574081f6831768284606ffc,0xc3900446a9ae094131e53d940cd729880c38f6954b89293463b7165244cb78fd745674094988b684ff1eb5c2a1542bba821d4e998847ff004c1229eaa207db3,0x1505c4f988aa2802ae0e27cd205ea3394628cd20e5bcc100838a310c6214519698fa8734b8d2ffc28ad71420d6b17b0187218c76e3489c62c78]) (by decide+kernel)
def stopd8_70:=stops 48 [0x63fe9b8fe28298bfbc98bf2891fe10a4c6fc28c98df250931bec212637c615317fa6a3fc24098db0934c5fe998fe15a98bfd311fcadd317e58e98bf0f91498df,0xf4ec7f1ed0f92ff4e47fbc1f25ede0f92fda6c7f32f14579232f2bc49c517c24f18be2424e5f301272f859c517c2cf18be242ce5f301672f8785317fb9317e91,0x28aa0af9c28a57ea48ffa8e3fea28ffa863fea08ffa7e3fe9e8fed3a3fee0f92f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 527 3064 [0xe2154f11aeae0838810fa0870c19c210d8aa9ffc57a899c3bfa891ec043514647d023e890900860c61138893b8ec11e82addd0e182f8630c1fc212a886fd4288,0xae8c091be226f01870c62044eebf4f35c4de030ea8aa24235cc22c8c7a30871ebff0061c7b107901571841802230204e313baf8c62a9ffea247b0110ad14620,0xea0f0c1dc235871208c47a1188d6284f6021a853e4587928cd6aa3b08c4611613f3da9ee83c3073018358389544bda891ec0435184180c1ac1a08348a84a6265,0x183d840157068837c1547475029121185186f8801df81184f8745e0871d309b184b920722118077e40126421184986fa0114c3189d308f20927a5b400d7aa7b8,0x465a1b509d3465a5184e08221d0e223f48d0552d9bc0430a72a8834a32d0e26fa402614610c24c719ac11a98f040984f85eb18aa0984d84378900984b84308f0,0x11e98578c2ac0d45505217fe2b8682299c4d9686b051]) (by decide+kernel)
def stopd8_71:=stops 48 [0x2fcc247f0ad3092fd6b42b4bf30908d2fc41d417faa63f9778fe5de11a5fea88ffa9e3fea684697fa9611a5f9ea45dd22ab2fe906497f4860cbea530bea530bf,0xc8356cbf40d3e5f85284997e1e214a5fba485297c27a809f402ba5b8c8a02dd008597e806acbfd591fcf2d415e6163feab8fe15aa0bfd550ad2fdd1c7f0ad747,0x2012b2f9009597e1e21965e87886597e4a21265f87892897e81044bf41abe5f8bb8a2bc90bb95faba3f9288bb97]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 520 3114 [0x333b503155191f0128e8138696a14d191f429a323e5a8aea2100eba81a466b4019c60eba81aa9aca2b0e07eed04bc5aea0864e2a835108106a247042116d410c,0xc40115aa1a16a14b3fc704fac47cb65c56863e013b80da471009dc1b2e8b4409f383c8fd437155191f48c104771c40a577cedb247c02330e8cf1026391f06d02,0x4de92b10d42bb3d2b10d4cf0582c27e6108dab43c51465a91828052a8848f8cba042338e8ac041229e47ea2b040456974b3fc7371f4045617c30cf119f98e47,0x69461a711880173126027fe44c64c141e032e0e1423116809fd9131930a864dd0b28c2d9c4fdd512b858c62b8209a0440785a8ae20a041c42001970462a8ad02,0xc434c038c36a01970611869825a08dca30a51850e14392e1c34c630a02806014d71f2026e8b1e08104d00880f0a095c10140208118c019707e4d44fa429e0208,0x74930f]) (by decide+kernel)
def stopd8_72:=stops 48 [0x41ad25f89ffc2ddd2c7fd671fd06b297e81d2cbf13f3432dd035196ee5280b73151fcc5424cbfd630932fcf4c24cbd3d30932fd018a97e2563f0958fe83584be,0x13a5fa0dc5fa00e32fe120506d867c2406dc24028eb250901d62f680bb74d8480db41ade5fa06a52fd06b697c835acbe4059228e72c93392dd00f097680c2cbf,0x9aa3f8a38a2bc51f5f49fd7b14727f5e47f18f405790ca02ef5dc7fd751fc69d0177ae63feb88fe8055cbf40]
set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 325 1981 [0xb28c9745a31861d608c30fb0c618738e3123708c0fc74402ec61ee0c3cc061de97da045e743f1d11250b118580a4bc022f087400bb0ce0025aa6b06d022f3a1c,0x95886a13f67a5621a99e0846d5a1f8e2518836a5a6a10462a8032e68c30ff07163d187d876a07f2e0259d6cfcd81878732400bb0ce2a9ac100c3d50072d68711,0x20d10241ad6335c5750c42c0034615cb3bc0801118c795f19026b8620e100173338c626731070c6267005cc11899c630c40c61fe15d4462060d98c411881059e,0x8b410443a167981575200d191687116d0352d004ec1c43188072d5100366001b32673d4621e1d28c67115b461ab1862160089c1a71822]) (by decide+kernel)
def stopd8_73:=stops 48 [0x3330952fc255aa4bf6a70952fc254a34bf33d145f99ec62fc919e97ec0cf4bfd891fc63f215fb0e3f909fc2df6147fd831fc617e17fb0230a5febf8fe68ff0bf,0x2bc23c515e11f18af2411e57b008f2bcf0c7f2316af2dc8c4ef4b73bd1fc254517e12b18bf2412a5fb00952fc6fc7f1bf0952fc25504cbf6ab0952fc254774bf,0x4a12833e10a09766c23fc20d32fe15e2ff63423caf08f67f2bd9ec23caf08fd8b2bcf0c23caf08f4932bdac423caf08f1dd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 627 3140 [0xb8bc400a7070a22213584600ab84f4043b008806bd510810174012610475231544204205216789f8682299e26cb4358a28cb4388154e708c972d044009b96312,0x57870b50404a71ae8e79b00bcc08af03c4024c205e624c0f11284b85d6017982b3fd9cf0129c6f0a80bcdeea1ba883820ad61c6f884608aa09aea080166a8e80,0x20e420a021b11116014e0129c6bfb1bf29e9b10780820d4010702607a1780882808b834c02cca5c041c80bcc7ba86c2a128a10788857895141303c0bcc20216,0x283c061c2f483c0a0094e100538d728030e05764a5887891af93108c4208c02f320093023b868125200838050942c4a05e60440083841312004b07ba7698cfe,0x537202df0837a667a3b86aa885f515820220988808099a2bd58820220988808534e7ab1040451b9110111b934e7a392235fa60283c061ccf483cd6504200bcc,0x18f0687116c102d994de2016f83894c870b0b5aa41016f84f40537542d5442f004ea0850041c029b95cb0113d28bc04ea155ea23f351167a802df14616b04d4,0x6badb21c3666682998cdcc5ba41a9e8e97cc4f4c5600cd834107044b60211850061c3e98ac]) (by decide+kernel)
def stopd8_74:=stops 48 [0x971ff6547fd931ff6447fdc1325f87184c97e1a61325fde0992fe109a93e3bf089f8413a4fc214a0cf6b31fe16e2fe107197f08b2cbbd8f1fe10f697f09d3cbf,0x6847f35d1fef35d97f79ae4bf497bc5fde6b72fc8747fbc43a5fde3b72fef35a97e5363fde29b2fd136f17f78dccbf5b31ff67c7fd9d1ff66c7f4671ff6647fd,0x36a47f6691ff69c7fda51ff68c7f5b51fd7b47f242f657921792bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 647 3183 [0xac408e6014ea9ac34423116c00a75446b29bc48e75358696c0522d4420061c25b054f3d0d006dc1c1158036e15437870a1c1158036e31e5b10036e0284600c38,0xc0c1708cb4015b2a82096a74411968ea08c40843188402de38c49e312a8aa2a8064e48c51195411885e518c7314211040029c26f7e1cf4be40130a210aa7a119,0x296cb8aa235881c47009b80dd447004dc1b2e22d143300266d08f38ebc04030a2d2cbaa9acf750d80a1784a3a025a2042a827a5b0e28064014f008e1f90845a1,0xaa0420490de710f86af606ea20930fa7175f0250d135e5a6f1c09c48e32e009b9024991b09e18be586794e0809260288013705a90b952009b90249920c9e286e,0x8801342738cba0a6f0fc236452b01101079cbfc5102c9462468e2780c9e0a06dfb7feaff44092688422d0c3a7fe4bfc360491c4b0b0d9018f3d41480d0f6388e,0x14388d717195ca6a07f510e82a96fddffa0f8868ea462108b43c70274758849af1d7f0e8cf29cd780a46028ad7401341f88a14738221185a891ec121041bfb3a,0x719cea0290445fe14f2d044009baa08221d0a78208874050ec1c47b1c5b]) (by decide+kernel)
def stopd8_75:=stops 48 [0xb7dc5f9918ffb8c8cbf1d71ff70eb97fb6bb8bfdc2941de3ae28bf0e3505f89b87197fb663f9048fe1c62941de41228bfdb11ff6bc7fdad145fa3d8a2ff6ac7f,0x9d38d2fcf145a4af1696bf2bdaf45a4af1694a52bcf147fdbd1ff6ec7f17b14578bc8a2bcf0a2acf0a2be60a2ba60a2bdd4452833f7282fc4df717fbb6e4bfd,0x370c7fdc11ff6fc7f7531fc275d4cbf09d7412fc87c7f09d21f2fc27496cbf3831fc274e0cbf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 767 2146 [0xd1d48c42116862102712382912db88c5c6b40a474678ce2a9ac0c7fc2b5d176b19ac3a2a3b7c55c66b0131fb0e86398fb834b42a29a33580a28a78cd61b116d4,0xd0099c24678ce0d4d606406a8685a02175b920c9ea54d419743ac14b9036244ba2d101e6b1133c1d820074d535d415a9c8aa8cd7918810d1d0552dfbbff46b10,0x8221c5504d6084e719741f83ce91fac5053f628c48d52240c9e0a06dfb7fe81146b34421168620d0d694990327f3a1d61ed4b9c7012704408a970004b0b584f0,0xa462abf1501827a9ae082d1f0955d914ff89b0c0346119078c82c190395a0b46c4d8656dcea3200d18146b0e00e990aa086b0d58c115954026ba8835880a1473,0x456a8645610066c5e660113d32270bc3223019119017d58f4355442fa8836a238c416978b4ac1c321f2105a4e1321b2321713638068c09909ada95a849aead05,0x602204a739e0645e116c2db60558659fd3a057324193f4c92d96cb8aea21d8851e6d81b079d2cfe9d02a58020c05b5e445aad888ac767ba86c772eaf2a885e06,0x90477e897a0a82c688422d0c0a83c865e1a541651a6d794063cf50520343da8f20558e51fcbc0a82c1bce2802ccad0113846af606ea23db4b3fa7360ae648278,0x1408208ac11d010b225e21a3a900a592310845a182477463044094e2bc0c8cc2b5d4084671d15804684670089d5158712ba15a39e2ada0e092f0d0a81c0945]) (by decide+kernel)
def stopd8_76:=stops 48 [0x32468cbf99bba5f4c0a12fa618697d3068cbeddb1fdd547f3d17552ff7647fdd71ff7547fdd31ff7447f44f1ff73c7fdcd1fd9ac7fdcb1ff7247fdc71ff7147f,0xd8d09e2ecf06d97678ee4bb3c1425d9e0f72fc9147f3c1b65f9dc8fe78284bfde31ff7847f0c93352fc32777cbf1e71fc32479cbf0c90db2fccc47f0c93312fc,0x1bd63fbab8fceae3fef48ffbce3f9e2812ecf6f2976783dcbb3c48a5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 960 2692 [0x3a21bf18c47b0d32370710c6208c11100ba10024c2858ec6c519c1fdf83504b423e01260d28cb44106870a0802ee04411680498b628a3121d1a8012604104744,0x85b004dd5358191f8106d0c81daf45188067c236f5e5a66c72c2f0033e0c01ff5447a16cd7d4d606476041b410100e2021a73c27f420d4745752aaa3ba8ac382,0x78cc8aca32d40641e1009f8b4dd8e586e2acf208c4009d856c0675cae840c92dad0ac04c91c6486b40c82c026e45188067d8e1db0137021fb1cb0cc00cf8311e,0xb639b0067c180d455358192b845b0b40b51c804dc064a6c74180cf8b65b2e9009b846b16bf206d16a190d501927b1d03af2d4df85b5af16b3d88206d12f0cf4b,0xa86dffc115445a1816a795fe064be979ffca86cb5e903b7e7bfc1358bdad7e40b52c83e064b697950d8fffce33cc41f16b5ec406d1462019f20eda4026e02d3,0xa9ac0c9ac2b5d0e2b464be8f992d8c94c19279d8864cef62b0c98c3ace3158237e5b761595815fb0406c42aff02d3f4bfda28c625fff5d90b7005dc5fe2bd8eb,0xe3a20cab4d5005cc5b464f61db438027678c4245b48bf0327708404464e6326f06023b3f81f159f1d63a84052c83e90bcbc7442116868a3100cfb1c374396ea2,0x49300b9ad833b632a3009f84ca7c8ca6c652e15994996b04ca3c6516164f19438ca0c29160c393f84623ff8193f81540f8832ad706ea07cb4633ffd444fe025f,0xb1c1f41961a5facbfccafc8038c69480a59632dc0caec08a458332b7540173019598cabc5b046426110027604225aae0b0ec65560ca9c219a72009f897801c61,0xdb0094e0595c04be149b01f32d70804d72ff32cb008762d819698cb3c654e102cb01918525c23217082bffa402960f96ada5e588632bf232cb00718052c33ccc,0x190d84153fa101775fe4bc2c47196d8038c2657e0d19128c4656e32ab5b8191900bb842a871979aff132ef232eb197385665c61d607ccafc0996faa08b278332,0x201261b5d04e30024c2b5d08c42761a08a6789b2d0d628a32d321f54766b42cb6c7149f200f6c6b8accc0c65fe32fb197b916d0615e158703f76825e2d750431,0x2a243a8b44]) (by decide+kernel)
def stopd8_77:=stops 7 [0x37dc7fdf51ff7cc7fdf11ff7bc7f4691ff7b47f]
set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 83 1833 [0xa9543acd39e20aa158687109b2d07629a32d3ff82100049954b4013b16c382f2a2722808600bbaa22d102180049856db0]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++stopd8_3))++((stopd8_4++stopd8_5)++(stopd8_6++(stopd8_7++stopd8_8))))++(((stopd8_9++stopd8_10)++(stopd8_11++(stopd8_12++stopd8_13)))++((stopd8_14++stopd8_15)++(stopd8_16++(stopd8_17++stopd8_18)))))++((((stopd8_19++stopd8_20)++(stopd8_21++(stopd8_22++stopd8_23)))++((stopd8_24++stopd8_25)++(stopd8_26++(stopd8_27++stopd8_28))))++(((stopd8_29++stopd8_30)++(stopd8_31++(stopd8_32++stopd8_33)))++((stopd8_34++stopd8_35)++(stopd8_36++(stopd8_37++stopd8_38))))))++(((((stopd8_39++stopd8_40)++(stopd8_41++stopd8_42))++((stopd8_43++stopd8_44)++(stopd8_45++(stopd8_46++stopd8_47))))++(((stopd8_48++stopd8_49)++(stopd8_50++(stopd8_51++stopd8_52)))++((stopd8_53++stopd8_54)++(stopd8_55++(stopd8_56++stopd8_57)))))++((((stopd8_58++stopd8_59)++(stopd8_60++(stopd8_61++stopd8_62)))++((stopd8_63++stopd8_64)++(stopd8_65++(stopd8_66++stopd8_67))))++(((stopd8_68++stopd8_69)++(stopd8_70++(stopd8_71++stopd8_72)))++((stopd8_73++stopd8_74)++(stopd8_75++(stopd8_76++stopd8_77)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 stopl8_3)) (LA (LA stopl8_4 stopl8_5) (LA stopl8_6 (LA stopl8_7 stopl8_8)))) (LA (LA (LA stopl8_9 stopl8_10) (LA stopl8_11 (LA stopl8_12 stopl8_13))) (LA (LA stopl8_14 stopl8_15) (LA stopl8_16 (LA stopl8_17 stopl8_18))))) (LA (LA (LA (LA stopl8_19 stopl8_20) (LA stopl8_21 (LA stopl8_22 stopl8_23))) (LA (LA stopl8_24 stopl8_25) (LA stopl8_26 (LA stopl8_27 stopl8_28)))) (LA (LA (LA stopl8_29 stopl8_30) (LA stopl8_31 (LA stopl8_32 stopl8_33))) (LA (LA stopl8_34 stopl8_35) (LA stopl8_36 (LA stopl8_37 stopl8_38)))))) (LA (LA (LA (LA (LA stopl8_39 stopl8_40) (LA stopl8_41 stopl8_42)) (LA (LA stopl8_43 stopl8_44) (LA stopl8_45 (LA stopl8_46 stopl8_47)))) (LA (LA (LA stopl8_48 stopl8_49) (LA stopl8_50 (LA stopl8_51 stopl8_52))) (LA (LA stopl8_53 stopl8_54) (LA stopl8_55 (LA stopl8_56 stopl8_57))))) (LA (LA (LA (LA stopl8_58 stopl8_59) (LA stopl8_60 (LA stopl8_61 stopl8_62))) (LA (LA stopl8_63 stopl8_64) (LA stopl8_65 (LA stopl8_66 stopl8_67)))) (LA (LA (LA stopl8_68 stopl8_69) (LA stopl8_70 (LA stopl8_71 stopl8_72))) (LA (LA stopl8_73 stopl8_74) (LA stopl8_75 (LA stopl8_76 stopl8_77)))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:3703=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 354 354 3703 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=3703) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 48 [0x8025397e45600bfac3f80ac5f801c32fc29c017e1523f800a92fc03e2fc7047f003825f8488fe12200bf002125f961fc0162fca0fe00a17e407f0040be0040bf,0xa8bf5c00bf3400bf0038bf00d0bf9000bf1800bf0010bf0400bf00e0be7400be00b0be001125f88005f08005f800bb2ff1002fc0402f83002f83002fff002f,0x80017e00234bfa400bf0098bfe000bf0088bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 2839 357 [0x29769ffe854de52e94d26a7a513691dc344ce4f5d2cb0a5962296251452cb0a7c4da83c64b77d12cb58c40e4375e33d288e4889c961df27a535e17cb0ec9b7d,0x4fa74b69fe59616585852cb2cb3fcb50af1890ad947f0b0565a4588a696ee26333fd4192d5392da596165a3796587942c4147f29658503fc779e96ca6bc297cb,0x296aca5859a5772decc4f9fee94b2c2cb5ce597eca8a5d42d410a7f8867cd16bf0b375fcb2cb2cb2c7999ff689f5873b1988a06da5fd150b5e8a90545f65f0c4,0x533ab98494816f2574da58a18c10d1bcb0bfeca585e78eca6b0a5f99991f39f6fa5b29af2f943fca586da59616585852cb2cb1afc452cb0b08f94f9fe16d957f,0x5ba7a5371c15e96699325c7154b67a8b535e5116ad27051ccd98149e0ca48226798f9f8a1d5e942852f949e59608a908f4630b50a057cda5133cc7426a2532f9,0xe968af0df4cbe08427ecf56863106d48866df4b6acb3410239bd2cff1d17d7b296159e233f31c297d1a6dcc2790d49e96ca6bdd3287f94bb42f96cf43509fb3d,0x3d0b6ca17cb0ff29769af2d1514450a20b452cb2f95d592cba8508c2d4281ad28a84ecaaf0b0d6590988be274cfae6e44969295ef6c9a136fa5b29af28e349e8,0x79b4108411f8ae26bcb274968f29c616a16a2b7d45a9bf955dbf2da62a88772d434c692965d3ea1b8239bd1af2e7feca5856fc670a82ebd0e667e4ac88f2539,0xe52c3fcb2ed2d9e8175e17c0410baf79671ca538bdd3d2ebcb8e5bc1252c507a502884616a1410894529c5e4265f32b9ebd0db3c7d61532554bb1275caa78ba5,0x7932251e85c8265293cdaaa5b6796e4b435e650be5a87f9a5284aea145a7a510e94d7a28c428337a4205c7f6504a145e08516bc3598e5fc92d494e3e96f5e14b,0xb50a46466aa5b571439c5cc5510ee5a869752bd28ad78526891d04210238ce2175e5e7e5a3ca5c2750b08c2d42825128a33cb724a62d7b5cc2ae75b3cfc8490c,0xfa96ca6bc2f962fe05b7d35e53d2885fc73fca286304dcb7ea6702e3f38d48e64b5024b7ea059d1bb3c7767049bafe9249ea8136821081033ac85d796585672c,0xa54790ae9e824fd24f3220d5910808eda7f965852d142dd1366bf38f9dbcfd6643c94525549d72f44a6125fb8e2b18218899c0b8feea2f456c19c43b31ce9917,0xa4db90a1fe3a5f4b2c2cba85852cb2cb3fd04c3252cb2d22c1d2ea1ecc5466df3b19dfcc22e40d2ce43f2457aeda7f8a3a2a84b47949e59fef182535e17ca251,0xce90ae8843b86da020a1f4c7cfcbe13c30e229af04a1fe7749df215d3d102638833a44226a08834cd9b4be1658165965a51f3ad9e0cfbe7fb32324aa92e24d34,0x9cb9f944786f1850f42f96535253c951215d3d2c6627bcaa6410c9a823b53dff33b4041043e98f9f88be13c318cf4467e638ee834436427d44535e7a50ff3364,0x640869b75e8a168a5a2c422d14b45d79659625a1169a92c4b0ba965be6160e9752be626ecf7e6484ebcc393ae444e5359a8655f95ebb53de47cda25d448e87d2,0x5965a2a28275e67c9d927dca2928f4a772af4d792c44b4b3099474befa5d7d448e23eebcb9f9447861cf421245af0d667e9bc88fa9e85f2c3fca4929642ba529,0x52cb2c2852cb2cb450505cc9b5286ca6b22ff2bfda1196ecfa50b2cbb5a514b45742965965858524961262c9b727c4a0f2904a552b54afed8cfa151508b45454,0x7fafeaa5b378fe161af2c0b0b2f88a279a8cdb6752a675107f88e8a1ea92da1fa547f8aa63926f1fc2f64ca900f9d727b4a48f488d51a5ff0d6f96424779fee8,0x3759c8cea66cea20a293fcb2911dafd54c9a4dd7f0d1937a42ff3fe50a94932911aad4e6123a327fbdb21a7cf4b6535e17cb50ff13e63b2574b2c4b2d34607ba,0xa494599c1ce7e75b336e7ff312564f654c97323a2bcc969e88be2a8ecdfcf0d89396415a0d288c8ab4ac325f62e7dda72ec487f3c34b6a7a5f74b2d165808897,0x3d35e8a22d0e264e8e7f95080be2df3999b3ed67e335e89694125a488226798e8b405f6525b697865fe91d2c28f388a251425cf0a08a8744b5a7dfa5b29af296,0x678b320244a892f249e3a26798f9fbba9d283575945f67a7d93deb90f4eaa96d9fe96a6bf3f28e96a1fe4f55985f159e516a7a5dee6d45f14857aee1e6db8e5b,0xb24cc97cad932593064d391d0e597676c89e527fca1f2ad2094ae53a92fb472e34e4b2f84c1d2af77d2d94d797ca64725a2bcb7501608e08aa214ea2ff3bfcea,0x8d9cfcb5932651e3a2150928af4a8b419dbf3e2505947bd269d782b539fe952d4cfb47bed29bf135ebdfe87a4525a3a5a2a282512a04a0823133b39e7cf86610,0xc4b8931293324df91d045e5ebc57656b6525ac974271097e661891769f539d1ea09afa4ddcfd167ed54b6cedf8e812ccb9f97cb50ff47baccd79b999e1cd6fcc,0xd3939a474a717882ca253af42cd38fadb59a9c1cfb80a43e9ddf4b614be52c3fca255284257369eebd16cf75e15d0be020bc28e2728a0bb3f3c99887a99c96eb,0x67c73440c93f39f98b26cca3c7467e064d782d939feb92d24b772f04a3e0898a27b093d2dda614be52c3fcb4df64b74439c410a090853a0d6cf5e66bf1cbf904,0x719c776e04fb5fe0d90f1d29af0be58bf821336fd56cd7850a217d05110ce6385a8bfd427a4d891df502ce85ae71ddb753cebfc0f26f17410867051cd7b2cc6e,0x19a387f94747267e73089929651c3fc4b4f4be4a9220b2aa3b3727484ad43947107f888b434a5f4b7a994e431b7e886731ca2451822fe25249bd23bedb40b3a1,0x83fc2629489c82cf463e7e812f87fa1e2a66290d54b6cf5fcb535f9f951fe5f0b2c0ae977b3154f41145104ca0b8f866da239507f8bf96ca6bc1449ca64e4333,0x49b92de73f3ffd2a11c14881496d264948ac833afe26bc18491dc643fc7b246159454217a3928c5f25ab8a9986431048ff044263e7e097d1cb321e4979a859c8,0x29e22f3f387935e7f87154b62bf85265cfcbe08ce6e6bdd66a8e6205ba5d599db322e4]) (by decide+kernel)
def stopd9_1:=stops 48 [0x83f17ff8234bfa5f8bf1171ff7e47f1b51fff2a2fff1a2fff342fff0c2fff022fc0282fe7002fc07c2fc33c017e00517e02317e48017ec0017e00264bf0190bf,0xff1102fc3102fd9102f9b5c817e21e3f887902fce1c817e4be3f899902ff7ec7f25d1fc974817f507fa840bf0c11fc00fff8517ffa317e4bf17ec3f17ffb217e,0x20d0bf1840bf0440bf201125f88205f900bb2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 2067 998 [0xc3271968c5536d9a8bfdb58e2250ffd7a29c061668f6731440c92d26bc107f84e32922929c5e3af064651f587fa47f37338c87e96c2f943fca3a151e85b4bd7a,0xa24c3912d3d13be5019538cd05291c8bc9931c41bf91168aca5f78a60998be651939699c2681912c75fedfa99c21678fce8db64c390ff9c67db68167432338ee,0xe94b4c89139651e9283493e769a1e528929d9e52cb75f50bef2cc193194ca92747339cd092ce6bcf4b65119c1450ff142f2a4c7557328ead399d3320a4959672,0x910bc417df3986a51e40998a69fb29a066929f4b617ca1fe51d0a8f42da5ebd16cf4a8110985f48ff293cc49ca7679474bd794f330e65fdf993fd66444937221,0x29192266a92839a2669a9552db3fd0be6bcb50ff5d98583a5cb98aa7a0251454e8c897aca6da1af110229c117732ff9cd109249494b2b5e7fca232a819a4a533,0x88e492666b9a2a7d0a150205af0440733479a10825dccdd985f206423249a92b6430a4d1936e4dc93e65079466551334d4a77226798e9ddac941aecc85f7ee62,0x5274ca4f34bcfb504a7672fc133184a95a6789a5e4a6bc0a2fe51d0b6976d1af2808828a3e8717f451d2c4a7a85f2164490937e51d9a364a596db129ea17dfc9,0x6cc3fc0b01054fcdd2a12d7f0cf1c88924a57f2767d29ce49af4a669992965a7b6c475e37738fadf9982262f95fe5599de6969f521109029008094e25f23e513,0xd4f5a440ebbd07335b98dbf6a238903e73124649b945349ed299cd473e82129c1c89cfddc0d30acc7924c53424d47220be58bf9476a749216d2eddb04a217c51,0xa04a1c74a5814102059c12d47520e2128ea11448e3cf159441a511a6ef3c4231ca20a6f5220779e91f9891fc0f94347fce5e4a0ba3f88a069c51e2b3e4fde24d,0x69476a08aa1a227a9c5c9f4cae72175045510ee5a868a63e821ca4c1e4d2a777de2e33ed411757aace22474d3d0e7a5a8aca2a868ee8413a832983bd24ae13e,0x2d474e4a6a2a823a1c28add3a70d1dc9dd291ccfc657390115456088f4e413e895d24388fba575912d47457510c620289d36728e9f5cae721c47d72ba4b3cb51,0xc770d3f390ff744a79ebc3fc7d35e46496f225f11290ff1df47425df9d7b7129169b08c97cfff5d042ba4c437cafa57696796a3a1a51be22b118e23f495d66a2,0x43f94b0b014307f96ef76eb9bd64b12962eb18845036d0fe8a84026e45482a2e7ffb90d4c62b6a0fe52cba9fe4dbb373cba5975f9658296313f6fe927a5b28a,0xa38ebd9024d28ee3338e2a96cf516a009b8a22d093828cc0143141a88423d08cb444098e08200ad96e618a4ba59616580a182db28fe52d594b0b34aee588b2dd,0xe14286bbf2e968a8a73ca2e53d2d94013714014302963105a2015b54e78eca6b0596647d1a02b60bee87e5533d1ddf4dfd58ec992696cf43444fd33d5a0056c3,0x7e338b5307d988013763d393cba5b3d02809b8015b0082f0a026ee7a71caecbaf404dcf18ada82f29cc1e4004dc6b0799826bdd04204010724ce8e7a6ff83c8e,0xb7e3a2a820166772d4351ea730571bf1070a09401370fbc0b088e46fe06928ee41394c8210811d54b6cedf96811ccb9f80ad8b50050c8f759829a3121025aaa3,0x27e0054c222662840350ffb4050c5968a5fa9250e426fb31d69f5d004dc5114015b08e3a2dbf6a20147639bd4f46710ecc78b98028e007fce8210823f552dab,0xa18b1d108770db502082098e67e2e1c45004dc0940143163a7a204c7109f324e750441b33cda02b61474211f4a23c2796de028618c128026e0056c51163a7a08,0x58d9f94478631850f4015b1600a18b1d3d0ee620802f609f9d415fa6249a9ef1db4041043e98f9f88056c13c318cf4467e638ee834a1984fa88a009b8f4a00,0x3bcb43d70052ca7303e3fe1a00a1aa012183fdd45408fe809b800acd9f9447861cf45198804dc1accfed6623ea7a00ad8b0050c5d4742499b404dc82c11fd29c,0x6e2804ee04a4c2398d41710660896800adb9e3b6398ac5933009dc131202b60bee966e52c5c74050c0a06da1fd150804dc8a90545cf80ad840143258c484e884,0x31c2c2710880056c923d46788cfcc70056c1c3309ea3cbaaa5b67fa5a8026e2825a80286239880ad8554f4b429e4ae968a8a0944a8e7941009dcefa5b2802]) (by decide+kernel)
def stopd9_2:=stops 48 [0x17c19917c24a3fb728fef07b783f90505fce205f90f85f867902fc80a2fc8462fc9102fd8102fc804c97e43217e80817e40234bfa440bf2098bf20a8bf3440bf,0x3f8b5862fc3142fd90a2fd9462fc9322fd8322fd9642fd0322fd904697f49917ec9117ec9517eb9917e69917ec8717ec9a17f21917e31917ec8217e09917e219,0x82862fc319f97e1023f860812fc306097e2d6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 2120 951 [0x26ce2f0904b4f410bf3bb548210ce0a39b5489939d552db3b7e3a0269613631b0c89afaa6cf226061daa52470142116a6fc6704daa4d5240464c02186135b15d,0x6a3388766388cd8d9a41d13831b549b0c89bf84dec6cd36c7d0142f1bc2509bb8daa444bc24129f5417826d5353598e232e2f0935eefa5b04dcdb0c89b784dac,0x5b13931b549b3c889c3827137708e2e271e1d4238969eec3224d62409154766e4e9095891991c46cf2222d0d138b6c3291ff2048636fd10ce638270ea9b34d4f,0x193679397913fe3f90c5036d6cd284edc85b54a13b372f3b3c9b0c89d784eac274ea8e89d185c4bfc2a9e96a7451a229e104e7c27368f86e88e272e46cf26cd2,0x92310845a093988fa50cfadc89b5480909874b93679046cc222a642409dfb7f913bb06e96a3fe3e90c4d9e4d864433cc733f128c126f11fc860b3d18f9f88136,0xc89f18d9e44f7c0969e8e89ed84f5db54aa7884f4c279ecfcd6e4daa76790e2a96c7669013b309e5b3fd864143386e6d53533f04cadb3c809e384f0da948981,0x8f27db681674090db1dd864793519b34db58e2227ce3679daa51cdca742fdaa431c947132f6cf211824ee23d94538bc76a90121723eb367948f3fe3d90fd2d9b,0x4727263ae964d3244fbc3a22ece25a7bb0ca3c49ed1dcc9920f2728c7e96508d3245627d6d864473c2e088babe17e3b993244b1f669b7e8867bba71c4ccdb3ca,0xa5a225b647127f475325c94ecf13fb09fb874b76a94ee243e41a23e65b0c823a6115b02236d8a4d7c75325cb39b549e96e329d8650ce72728f427e63679d8644,0x2d9b0c8a0d8d9e4505c0969e8e8a098503db54a2d9e8a059022329361943b3c8a03b6a9104f3d9f9394e2cf740500c27fedaa41353204cddb0cec524f130b53f,0x8553d2de965d05be688ff90a138508dac507ce86d53b0c820894f505089abb619111c4a0d1ccc952538bd6d52285623eed864475c2e8e223eafd3ebe39992a7d,0xea23619104c3c097b84b7c8e250e8e26499059e8c7e9650b6190476c22be2788919be07e1a389926554b6cff4d86476a9143354d9e49e2766050bc28566f89a5,0x24f740513c2896b65399f88d8642788989bd144746f22886143f0e85b129c16c3208ef8458c8449d764c6f3e82876050dc8102daa4d8641044f9c27a6110cf31,0x766359f52d864424538ce1b34825382a369f6da29d9cd864478c2e22256afc6d228d636a9014671b348a31aa3a28be145b5b46d5228ae011050a29adfa2386cd,0x45addb04521c26c322850dc6cf202906147f008a1397028f61050ed5263899d8d9a444c5c228ee8d6451cc28de1d11edb36a940911b1f5823ce11676cd2225ec,0x88ea7223fc528c293ef502876140b0db41b34a3fa53d41133f08f04c6d1a4fa25380913b3f7608f5845ac844cd94cc69223619149b0a4b8d9a4524d51d148f0a,0x814ff0a7d853dc29e614ef0a758539c29c614df0a59b53914db0a6bbd1214d30a678532c8531c214c30a5f852ec852dc296614af6a73e8a55aa2b14a70aa1a3b,0xa9615470aa18153f7a2a8877153b5434529c94691752b14b2415377a0834f558babb48a9980df454bc2a5615270a918547c2a3615170a898543c2a1615070a81,0x5870ab39213b4e85629ae149f10d22b06f438855fc2af61577215730ab7b53942ad61567238815633a4f155f0a9b836a1fe64f3e82ab615575440aa9a9c553c2,0xc1eeea7287f4854e2b6e47a056cc4fce643d02b2635391d15af0ad587f153f01f1ff0d052bc8230ff35397782b4e15a35442159f0acd8565c0ac98563c2b1611,0xb054cc22a0614b71abc85fa8bb4e733cf1470570c08159702aded4e474550c5fe6c921a0a59835390afc474b25399cc84f1de083fd3ee8fe8e28e3056fd5056e,0x8ee02a160d15e6cf339915d31e8843b86aa881038e4f31507068ee388573c13a3a18c48744570dec56ec1fcf119f98e2b9609e72f28566c2ae61d0571c8551c2,0x88ea1022a94e21d15df022a9e10a898d7a4134b26a7bc6fd02bb640a3808adf8159f0abb874552c2b04543c297634691d5788131f39915d708419abdd10810e8,0x8f8d0a502ce08aff857ec118ea2623d8abf874554c2151b0a618d064d78afb857cc2bdea822bd6a9e828d22aea13c579d511e8af1855ec0877d8545c297e59f4,0xd53d016130ac2310b07874382ace049cc8533c214a700b058d6e43fc23049bc0a659543fd9e2c0e1d3d0160306d45504049ac4e298e10aa1a67321ff5102050a,0xad53d0162719cc893a2c4615cf081161f0ad18127f538b0daa23d155708549c1a6bc119cc98f5049ecce210aa2b10a918c4242f846093b814d32a87f8729c585,0xe17f2d826d120b1db639058dc86fe4ff04d9e476da82bb6015a70250e678aad8563b80a978340fc333c58cc3a7a02c5e0d46733504a0d8e2a562f2935e518858,0x2a88e093864bf35391d16430b1f8f727123880fe919ee22ce6166f23c59ac4f16670b318ff0597c2cb60155f08595c2ca6164f0b258591c3be12984e4590c2c7,0x2d2e16930b4785a2c27c5a1c2d061d36692d826d126c722045ddb3c8aa1ff680b3f89d1f2792d9e8ac59ec1a3bd4112fc51e993c9d32e809e993c822cee2de5a,0x6f83fe12984e50e9a9cd416b30b5780de937e405a1c2d0684a61392fcf445b535391d40208e15f8c620f70bf16ab08f09e2d4eb7ecf20b5185a7c02ac6045a6c,0xe28c46c722dd638c16e754b43405b8c4e1182dbe16db216d70b6985b3c85b2c2d8ed4e416c30b5f844a3c251622f98c2554b65ffa2d76a8ac5adc2a868ee3e8a,0x2305bfc2df616f702de6550d0dd92fc136390d16eb0b458591c4e2dd]) (by decide+kernel)
def stopd9_3:=stops 48 [0xc2f8304497e20317c20317e182ecbe0c1765f8b7862fb1062fc337397e66e18bff43f86f45f864ab2fc46c317e14a3f860a52fc309c97e79a3f863cd2fc4147f,0xf30fe3663f86505fce0c5f86f85f867862fc30a2fc3462fc9062fd8062fc3262ff8062fc3222fc32a2fd7062fcd062fc30e2fc3342fe4062fc6062fc3042ec32,0x40685fc8805f8c805f88805f400bb2f83d47fdfd1f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1867 719 [0x1a08427ecf566cc655f36fa5b562e4e1d23c934117231462171f06d4b49c5c6c2e2e171311e493dc96cf45c3cacd4267822e8b8585c1c38e3e9ae68b8184a4c5,0xb389ce50ce5f8bb18e305d7c2eb6a969e82eaeb62ea6174f0ba585d1c2e8623a9280904205cfc0b9d80b6f2171f13dc82d1e164b17e2e6e17330b9785cac43f2,0x5915c4a0245e4d51c8bc7a75942429182ace0af642dcd6fa85e2d537f17872bd03249922ebe10bc1aa0bbf8d177b0ee4eb22eee05dcc2ede0745dac92491d48b,0x8932494a4a02417a29ea1917b7146217b314049c60bd7aa5b52759a82f5617a702f4655045e7c05bb8bf049324a0245d6c2d26164f02045e6c2f2ea8e449ce67,0x402fb617d70ab584a5c216fe2aa96d5e1592759175f0aa1a3b8817d30be781d17cb0b5b89324712494a4382f8e05f0c05bd817b30baf816970b298bf17bf0bdd,0x1aa5a1a47b28a74788bfdb5c23044b6d188f6a5a6b88aa08bfb85fcc205fbc1ae08170645b3d1169b0b2b85fac2fcec7890e2cc9b28571281917e3217df49b28,0x81b1ae688e302e55107a51823b86d4b49c5c6c218130c0789f26a6b8683016010125e8601c30064288824d3d169f0b2d89c5ffc51885b9c47b351035113e48b8,0xc50322f3e3d16bf024826d450324ed21c183b268c118377a2e960460cc305ea885f5c7bea5a2281927690106a0c158609de92f0608c2088173b1a7a0368303e1,0x281928c42f5e154b6a4ed247720230ee10c39861bc0d4186b0c33bd2819186308c2f8616d3b4eb8c2b80614c309e1a86830969da4611c3086183f5acc40885f0,0x628c313e35c189b0c4b8624c9f11e9166307a2966188f5bc38208c4590c438620d26c8940ca380b6185a8c4f47e4597c4ed21a030fe22b9f6a7a30f628c42fb6,0x18830c3d8616c307618230c0b8600c2ffe156f202e1c517fb0bf7817c70bdb85e8c2ec6173f0b9185bcc2dde16c70b5985abc2cee11e9166300c57818ab0c538,0xe84fb2204eec117df54562f1e04e78b65816a73a91e916670c758b4639c29f663e31c618df0c6d8635c0c698633c319618c70c618062fc317618b708c59957e2,0x19130ee1a5bd1e94321e04642c839e0320e1903138c7f863ec8e31ee431669ca7d2d8250720c798539482829c94310e185f23a27291573094d842e2c518ef169,0x459ad48496c128392619a8819370a3d40c99ad064bc4fd35064ac316e00b9308751d92719271ae4fd21c192300c8f83410cfd231ee2de23d191b05c789c645c2,0xca3819434ff2815e2064fc138c9d9238c95a7f9b7cc52148ca188b0c3191e7f912629157716f0b9714409dd822fc6a8ac5e4c0b8385bdd3f48af16cf16f1472,0xb16f02e7c5453aa964657c2195b16d092211ac116d316f11b9166f54433b7e32ae18bb1e96c654c4f525092521217363dbb98ce37e3a8e48b5b8653c32964a25,0xa809065dc819730a5e9040cb7851ea065ad6832ce542c85b3da1644211404e3882f96e444a714a859119570238c7dadf2dcaa71a9a7d10cb18b685925e811157,0x80660c3a020805e094e0cbfa869432764718ff0c5fa5f90a9e4686925e84855fc253e02e8c5453aa9a6859118e6b47a716d702d56751e8dc8b39a9c9f4b60cbd,0x7af4667c30ce18271ae1756199b08665c5b6c40a674638ecf45b6c5bd2353efae2529220a432fe2de52d2174e19ca524b7a372096c664c331e2869198b1e8cc3,0x30d6182b1ae175ef44538b38a31c5d8fa2dbe4274bf4667df5c12869281910336616b880cd78f419ab5a0cd395b450d223c271281910668c16c443398e3206b,0x61bc05db89c671c03386286917970ee1a223645e4272d958ca19d140c8cdf866ec318e0466dc7a176619c1154565032222e46271c4f4b6819c64fd8e320e18c3,0x91592719f30cf783833d6019e70682f40a281918cf153c85dd8a72909281915888f916928c433c63d19df00ced8a1a446b8ceb819d30ce78190b0c6591e8ce58,0x89cd44343635ea21a171e8d0980683c5b1409ae341610d038680c218d71e8cff84178619fb068cfb89c11dc34449c8a4870650c31a6061cc05df90ac5e6c0891,0x4348ca391c643c31be5e8d1381286925e6b85e58688c08d0f8b4f41b60bf382fe869108d608b718112f02cfe4894fb8848636c30ee0bc714e33940c8b87844ac,0x2d8695d42cfa2b1a53068ee210d278a166a7ae881018e30179e10bf58f78899911901a4b1ae348e1a430d1f8f468ec0346e2d8351140c84e0346601a2f0d1585,0x86b0c357e1abb00d5b86acc355e1aab0d5386a8c353e1a9b0d4b86a4c7f8d47bd1a8b0d4386a0cac69fc34f61a77034e61a6f1a34d6771a671ffe834c61a5f0d,0x35de0a7bd988ac9ee46a3c35d6f410141c1ae70d718f4d435be1adb02094e35ae435a69ee7d154347727b94359e4274469ec05ebbd48469eab1746b2c6fa0d63,0xa59fe39b1b0f29d679e233f31c9d66a1a0d7b8447c2f6c0d8590d698560940c8d4b86a4c0d279da8360e99a79e0d8186bfd504a71afb21af708d79bda8693dc8,0x3646a817c610d4f8759e73ea23d01b1f068226691b0f0811b1b017bec71b17069e8d4d89ce499a46c4ca759e7]) (by decide+kernel)
def stopd9_4:=stops 48 [0x45fe2545faec45f9ac45fe2085f82c45fe20892fc4622fc4ec7f2bf1fc7cc7f6c91fc2ec7f8028bf8118bf2500bf6100bf8088bf80a8bf5d00bf3500bf8038bf,0xf85785d97e2fa3f8be85d97e4aa3f8b7a02fd2bc7f16f445f8b79a2fd2c47f11f1fc5bc217e2de08bfc4a0bf9d88bfc41325fe2c85fa0c45fe24c5ff0c45fe24,0x20bb2fc405d97e9661765f8e28fe6763f92b8fe15e3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1464 1737 [0xd004fc8b30062c8385154a7a9e94813be122cc75766051bf41441050abcc7cfc934038ec4c123fe8c95cc560802a6439a2cc755e204c70071d51050e155e037e,0x2006fc6388a7a7b52ce2a8ac01bf2ace1e6089d4f6e44af305016539443a50041c50e7af224f98e9600edaa096a7a05157510009624c01e70250038de9c96a23,0xb51205eab09070e9a3bd42f9822ccf8652bcc5631ce566cf2ea23d028688553df9a75f9c8cca3116a7a05006fd50b2f988129bccf6e69cb511ea3cc56ab38798,0xfd2d45651772a13b1f54c024f0682042131c77285063f9902408530427954b6cff4b5159445a86947709031e8e86e3813a396cf45651069477167af4234df04b,0xd4c7a89d306a08aea7bc017b1687710168574118250acf2e4591fb245036f5fa3b96a1a69a2a13badd329e8ac0440a133cc70e23b8049e4d2464393ea9552db3,0xc093c281b624e2281562e8e2ffa0014f1508c6217fdde1c4209e5a1eb80296b4c0f8049e115cc74ce652dff371ea294c552da8845a88770c4c56025196fa5422,0xcb5f42049e1933747014f27c024f20d24faf87ae00bb88e65fe0127813798e80a791aaa5b3727484aca8e2029e40ffaa75413cb43a8e96029e02824504a23a04,0x696a7a0b94b63b9463b41268a3153c45158874a00cd8a526243328cd60962399f8ee0515a034a67e4982e7a58ac7728cd680a53ea09c622cc0a00c780b510509,0x4773d2da5cc56519ad0c6139e96ca31dd427108d72da31ea24d98aa6b28c43b814575153c4ba892667bd6e60508c01b354108e68be6518eca13814f4770296d0,0xa57e4bc5d2ca61c4b646bf25e8ba8eba6689f1fc0f94d25c97a74aa9883f92f12cb1dcb0e1aefa82af33de518ec3801261dc0a5b0093c22e9e5a2d9a39ccc4b0,0x82e9c26339411d1dc575163c456498ec2729820945769d44812a45a869e945600ad80a1aefa2110a242589603298ea625ab2c0be59b49952f9f6bf117f94d729,0xee182e74108142227e22aa242138cb55e556120e04ca680576041a49823a433565730d66a1cfa6b8a6510a63b86889c261185041289e8ac49e63a6f337d4811a,0x952a64d47352484718237c3b979e03f6042050889f88aa89084e32de7955c263b099a03f628802bb0914578aca696cf412887704a057415944015d95e6a893e8,0x20da80096b7d37f5651df799a1f96cf4451116ffc5623a4f344e9a093d3477ae24306c51022450442891625565001fb1669616d944b4580968b05651024c486a,0x8fca32df4a3b8ac6331e9e4988e66973005ed53de2ba8353d0d0f669b3416cf440520d44d0ae014e1d2d9a28959ca7aac772c65639aee4307caa210aecf5620e,0x48385892f8fc133554b66effd12f8fd150c6211de687108279687ae00a595303e5332b98a3374f6652cd1ff0]) (by decide+kernel)
def stopd9_5:=stops 48 [0x355517eb8354bf341aa5f86a842fc106a97e17e3785f8fe4d6378b08fe1da3f95e8fe176a0bf0bb0992fd005d97e17698bfe01765fa20bb2fcd05d97e102ecbf,0x8104f98105f881e32fc419d97e1fa3f87e882fc416097e1a23f880d12fc405297e10a3f880852fc412f97e1de3f877882fc405497e1ab90bf401aa5f86aa22fc,0x48105f8c105f88085f82105f88b85f051882fb40be23413e237fcbf302f9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1606 1909 [0xea3a0515a108129e6331d439814561f8710502fb092f10899ba389f5ba4d5c649e05f6154b66effd12f8fc3513aa09e5a1eb802ee94cbfcbe663310029e1d2cd,0x6c7308c4211ae5b08c4573028699cd8e753d1937ff29ae7222d95ccd73598e96a086814b6804b53d405f67fee9ae3252d8692ccd72f9805f648411dc481a798c,0x86e2fa08409628a0586044b51594771142ba11ccbe89151445962512894b5652ddcb027317e89140e8c51f456510074628eeefb50ce6c73a821a052d872a80ce,0x62e8f2d140b0c03fa264b30b661f7fc02c326cc757e652dde0915153b940f0c52cbf50ee90500f0c504a16aca2285f47728078674d1509d12d99e8550fbddca0,0x6333deb331d6798146fd0810515f96be8f4a988294cbe61bceff014f07f3002c32bcc76bf48afab2a014f2260586551d2d3e3fbfe238c17124c0b0c87f1141b5,0x7332ce26604988fe67bd33cc744019b145621d28020e2a084c4d9dcc569b325ec731d1dcba827a0515750d28009624c1711623d3198ad0e60accc75070a21582,0x58c8f2dae2c9e9ef0c4706218b00c1c509c70e92669a154b42c09c304df8b47aae140abf0251da98e8b306d9c8cca311e814575100366281623f99ef5d981401,0x313c18962c01cb14d344c270c137e288f2d3d158ea154b42d163a8f55c29a5c962285178102f028183b1ca5b10acf43477116b1c0c1ce5c9ed4f786119d11440,0x347aae1460592965802d604202a0a02f296585854c2401cb3b52efce7539dc8130e09832a96ea2a8acf4550d1dc2c072c5028bc138609bf7bcf47456828575a4,0xa005ad1748d3f3a74818ae0c270853db40276016b027a2a868ee0c4725427516ce9c05ac2b0e3db206298b4288252329c42b005ad5154b42d43d200b58be6a7,0x12a64a5802f62d9eab35099e08ba58d38fa7bd169375c90c2b0d4f4f7940a5d40c5b16200bd85649d442a96968017b14388f4a2293504560222c12a108251288,0xe68f300bfc9731e6640cc9d98d1cc0293002d604b0e175044479ba3de590448631916cf4a319d1442a818be2d12600bd82306a7a7bea08ac552d2d14561c47a5,0xa1168a8a05262cb2c0bfc5dfed80526297f299c805fe8826ca9de67d0c6b0617b1e52c0b0b6ca094b12aa750a80293071659a906c95fcd40c675bec274997ccc,0xa5961afe971f82500b3168f28047e8a6431bdea4cc4d98cf31ae69fe6009d883996332e666ace9f6e76811f8dfc867ea08fc232d12d871043305505e53d0a5a2,0x638e7db307488909e31d332a0b4174e183578a07c023f0588a728944dfdb67e8aa5388047e013b17e96840ae5128ac4ac33f500276a8ad40b7ff7a0a142811f8,0x251160d42c40f9428a602d61552d83f881f02c7e02f6005ac510013b01f0400b58bee41063997a5420406c316d5ae8f675176602967599b8fe2a86c7eff802d,0xb90418ee5ae98675206602ee9999bd7e2a86c7e029e005ac107244480b18279c5fe2a96cdc04ec25fe051017b002d6f4d228951ea2968512a120b4e50dd0058c,0x32cd36cea46cddd2cf1fcf33e7af3017b76cea1b4a4a226509dc709eb0504a5380bd83580940b010a1b97f800b1a3f280b5821988009d8bfc112d480b5a62930,0x51002f644c47a5031fcdf3979a28acb5102414074c02f610231e22b1161312f9f3cc785147bd141111e6a73158dd4cc128f88cf852831ec18662d0017b]) (by decide+kernel)
def stopd9_6:=stops 48 [0xc53c617e29e10bf14f045f88505f88f85f867882fc40a2bc40a2fc9082bd8082fc404c97e80417e20234bfa420bf1098bfe020bf1088bf3420bf1038bf10d0bf,0xa0892bc224264bfa41125f844a62ff804497e38224bf181125f840892fc104497e52e3f9118fe3de3fb658fe207f7091fc71c7f14fa45fa5a8fe2423f8a78e2f,0x18b0bf5810bf04b0bf7111fc3ec7f09b1fc8947f089f85f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1672 2176 [0xc3740cd46cea54cdde2cc57802f621a508d2a4944cc802c6413de156012631e151ef2d4416d47a05414405ec50a08e1906759cecc77158c663d3c017b140a2b,0xacaf900a2f54f47447bc10ad06458be904839d5cd5c99926a42ce50874f428bc82c05ec0831f98f15e2b4993017b0a4b9b3cdce62b1ca99c251f2190058c190e,0xbd8a092ee6a2116602765f993d4864bbd2d94653ca0814f4a052da04b5044058c0276579a2ceb21926288a7a5b28c67425efa8191e859d6cc44cc93523ace58,0x329e91884009d8b68630b128e4f4328cb5f0678f25a4400b98016b14925fc871064f8d7c398c6094b028aea00bd8a7bd54c7aa802f603f0c9b1ae5dcdd8aa1a0,0x5ecab316f9c7ce6e63e8bbd3414acd67e790caf061dad67531660446e3989ef2d4017b13135bcd41158510351020655a867873110842b005ed511c606538104a,0x46ed9811124a4802f627a6a57b3531c4ce7bca5d445102f5dcf78c616cc1028f0cb353cf1e63b8ac6331d9cb22e4400bdaa7a2b10a60a10129d9fef0d6622cc0,0x947c865fbd2d9463394f78c600498a7a50296d070b04250432ec5114f4b61c42a8816799cc49982bf31e67333a598f1cd0f24fcea7ec90cb7061fafe75336603,0xfcba8edfe051d76ee9814b84f8fe1f0fcd778ffa3814ba5c5d287ca8553029708fe25961f028eb3650297203eef0e2010cc3096d6305fbb33d004ec37ce3f899,0x7fa8a3ba46952bdd116ac40afc3e9d42823a50d62bc48d29cf28e97ad5a264f37cf2823b941d60af9f5fa0fcd0053c0500a5c235f85bfc0afc4f2814ba93b70a,0x25998cc0a5c163a906653dfe81434563ba04c93a9ac3d1044f0945c99e9ef10ee2b28089e77d0a8a288ba709abd4f9325981998be7efbc2ab7729606662f994f,0xb3af42aac1996746f98220af7de2b017b23de00b58331c6fe52cfa215802f6005ac8271c84e88517857512d4d7aaca3a69e884102971a6bdf788563baf7dfa9a,0x9b3fbcbbe4095d5005ac25d60ccf021080415ef29625552db3b7e08aa21dcb50d2a17bc12e70971828ec146e026ec37e145e04219c1472d8020e0443b8694f78,0x4b0ff86804ae16263bc994b005ac1f2d9e86a133d5a74b359c15ebe126bc7225de0cd307e8a847bc095caa5b005cc7bc429dd2000bb0095594095c91474038ca,0x8151f581f84ea8479687ae00bb8014f06804ae114cc400b5874bbfc0fd2287ea1608a8e514c095caa5b3700bb087c0a8facbfca84108ef0f9c62108f2d0f5c01,0x9c27e51596a2a892389799066b8b6a73c765730d3198e880bac017b2b0fd228884a802ed7f8015991ca04ae194c44fdfe084095d67ca3c0acc2a96cdc02ec37f,0x994b62b08c6700acc8a8a889f880539588af4c15e28e05660cdb005384fca2288e2b2da8af1d825732f9869acc400bd8740bad5800e9908427e22ad5347d4c02,0x96c19c54d6264b32712f70866f8f401a31ecf066ac38908aa338462108d72d85043fa9aea08ef50d159467a6268966518ce5a822b0296d0096a7a80acc017621,0x2285742f997d0a8a845a2a2d14b2cb021316ef9f4273c155ed785178a16695dca581098bf42a2a04b037b17d004dc0c260d1dc037b1753d742319c4515442b02,0x41e43fa03e8f4149e042e365407c020f067581b1c51fc016b0ff868041e3598ea2cca5bbc1069eab174b037d121282009f8a8b0339de8107823005ac2a868ee,0x1f8107abf2ff11e034e2795d345fe6252041e0cef002d60053c1a11cc0083c8b30afc4bfc0a2042e4c9810785163a00d38b4f8fe0c7e2041e9748f0f852788a6,0x400e9823fe7a00b32b42524c9e6f9e005984509e20af1390cf3002f604f4c25986a3cc76a14085dcf5]) (by decide+kernel)
def stopd9_7:=stops 48 [0xfae0a32fcd05197e14638bf0a3685fc80a32fc605197e4163ff018fe79e3ff008feb0517ec1617e81617eb0234bfa4b0bf5888bf34b0bf5838bf58d0bf90b0bf,0x17ee8234bf7548bf1651ffb0fee9117ee9517ee9717ee8d17ee8717ee9a17eea417ee8617ee8217ee8117e14628bf0a38c5f920a32fd805197e14688bf0a3545,0x3a145fba8c5fba245fba605f9c1ece0feeb217ee90]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1355 2322 [0x219fe005ec081247834a00d38442b24f7544127983849de57810b8093ad5033ec23b8ad14759e73cf40939c2b04010b8936c204938c067bb1c937c2b3d28034e,0xcd2f7d40d0708b0512858941c2b25030874273c0083847bc42b00d03127f84585737428bc00c261bf4127d8085c11fabc56802cc49d6021700d389e496e15de5,0x2068b99c4210ac021714be63184a46251f08946c00b98344d4f249354016b0041e297cc230343c052f9b3c945c4a263d0250f0aea2a880342c4e2a868042e297,0x50c06fa840ce4a7ec7253b06849ae4a6e158ee1b6cd73d58faf6c564a660d1dcd7077da849f6a81a36120647715852f9b3c94bc4a5625271e8843b8aea082210,0xd3d08c4024abe04c744ab63bf45b0a798e08cf467c88512a58560f7e4a761d045b025b73d04aae255308a7254f00598952c1c11dc34d725470edb0e6bab1749,0xd9dbf412b584131e9e4ace10ce901254f0ac025b2253f005ae578a5529e20042c08578a2d8812d825670218cc71004b6256333ea7b52d868012d8956d531cb75,0x4b0648c1258b53c2587227fa822a96d9c041c12c192304f4b64afe257b219c95dd4f53da96c560ce4ade42257305396ea2b3d08c412b7854f114e7ff68c42116,0x70ace319c0968c4b3e67d4f6a5b0d0025b1c6218ca792cda9ea7b52d804b6013d259712c9912af844b1e0cd909cb7511e92a9856118863154115456012d82310,0x8975c9f03e4ba61fc3447fc11c25cf21744972c2a84b8e25c32125a76ba25bf12dd896dc4b66014b240d392d78096ac2ecd92d3b5d0fe1a467792b5833241255,0xa56e797f92ffabf01772353e00a7848e212fdaa897dc02ee125f308f021b13c97bdae4b4e2bf0d271b92f58979d51d0177240d392f180977c2efdc969dae12ed,0xd4fc3498cc3a4c5e4243b260b08f498ac1a5e15931384988c00c1834987c4c3639e23930b874984c4c1e14b3f4fd2260b12f789e6c981c73c77109f930181d81,0xcc6265f0af11c740996c4cae113f4898fc20436125c3069b826530af1d109f9327aa20992c3b57a0d264721d264304c7e10d33131daa7a1a351d8687098dc5b3,0x9a5c00f3800e3134989a3c0bc44d1611343844cee4043644b8e3d2683069f90802ce267f27499ec133b8499cc04cde1bf2d881670d3b0ac99ac24cce0071c1a4,0xcb04d5600d471363843a0a2d84d8626bf024d760041c00ed800e3135b89acc00498749abc4d56412f991e6c350c4d4ea9e8052626a3134f89a6d512047a01498,0x4d0e267b132d8995c4c86262f13098983c4bee0972de8937f89bec4dee564de6266f1377826eb13738d26e33b936f89b6c4dae5fc96dc4da6f4401d713679226,0x3071d806a58274713a189cfc4e762737139989cbc028e272b04c2ea9e93938563b8693918014703be938f89c6c4e2e27136fe138789c2c4e0e09c0c136589abc,0x9ed402931ae1c5535c9dbc04ed602767002e645b44e66270b2104ec6275f006a99024eb609cbc4e0e04353c4eaea9e86a275313a79089d2c221068ee04e56270,0xb06afbd0277713b789d6c4e96d7278754564ece154347742135989a3c4cbe44c3625fb12e7b5c278313bf87425b713bd8356de813bb809cdc4e1e04355c4ee6a,0xa7c4f7609cec4e26076200d6313e389f0c4f7e27bb13db89ecc4f5e27ab13d389e8c4f3e279b136789adc4d26267f13318991c4c66261f13cb89e4c4f1e278,0x8034644fc627df200c5c4f8609d0c4e3607621ad627db54f4029307108404fae00a4c4fa60088c8349efc89cfc4e2e413e789f2c4c4600d6727e2ba88773d2da,0x2b27eb003464093e382747138f826671386b789f9d51069e]) (by decide+kernel)
def stopd9_8:=stops 48 [0x3f9598fe29c17f19c17e49c17ec1c17f91c17e81c17e11ae0bfa4e0bf44e0bf54e0bf5ce0bf34e0bf1ce0bf68e0bf90e0bf18e0bf08e0bf04e0bf0eb1ff8147f,0x82085d821992fe50fe0a517e2fe08bf0450bf9d709fb828bfb918bf2570bf6170bfb888bfb8a8bf5d70bf3570bfb838bfb8d0bf9170bf1970bf1731fdc4c7fe4,0x7c47f043e25f86b8fe1ae08bf0433a5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1530 2555 [0x142a0b0a4f2e69eba45153955d051761975d06bbba30052c3f887a269ca621068ee3bfaa85004ec8f30442451d1c19e1cf967f3308790d737a20aaf559474d3d,0x6c73da8696c050540a158f4fd095532797e796cc789f942719e06bf9e3116dd8efcf41515016043e272ebea606bdabf48a2a72aba0a4eec3a4f5cbd8cafc05dc,0x1347cbe3c453ff821b1e88c421bf2db3a2a2a227eb1e498810f89cae61b165798f13f284e33c2cc622d8af1d768281b0e09c76518cf116cf435093b24d08a1b0,0x8330d9b33978f293f94e16e3116d5c041ce88a8239805da5c365c22d94b35c5728c1788b67a2b41ae515c534043e00bb18cc0a1b263da8acb61182f0087c82a3,0x30024c839ae1b5615cb28c1788b67a2b41198fd72c369c9188422dd4017333a0e06d18272ca319e22d9e86aa8284fd1c381b3ea8ecf6a1a5b02776844c4087c2,0xa16cc0dbb04e5d4128c678847a00d190ec399a3a6cc36dc5198f28c1788b67a2b40111840585f3270db31ed434230088d5052462766f347a5cc36bc7b51596c6,0xb50a0496e78047e0b1050a00258a25a9e8047e1154347735ca84ea2599e8735d58ba581be9659659658f5487a252d594b0b34aee5d7f4b2f5c5650d1dc1dd7f6,0x2204c70042d51542abc092c5046731d03f0092c5a9e81434b67a08024b1a7531cb504f4770d2f9804f62a04a0822504467e6382004193ff2214c98ac1efcae63,0x90e63a168004b169ea7a05008fc0009624d02501288f4866011f91ccc027b2a8545b40d447331d4b98146fca8288263e7e298903480ea62b08e628d66013d95e,0xe6f7328c45a9e814024b0350b0b66812c292139447a633008fc3b86a2cdc667a5b4208c115456012591e6e73034ea23399ef1499804f62da2c110e9401071438,0xf71fc2c03e589a51516229a5bfe03ff8ff2880c98a1eef0050c50c93288117cc4f668a08d7a8047ef4a5b321b9120cc56a737f98825b12cf40a1a2154a710ad3,0x78b9269d0090c3f88a069d23d173e4f2865400286a804860dbf17ccc66efa9ee1658596b9341622cb2cb2cb01b2c53fe5d599a912ca46201a3da9da25aa80296,0xfe142850a14285cf942d2c620c050c2b560dc305a01a3ca73b414080a590fe8a841f521c88a04d36ff80286aa1de1fea330d23812187f03e50d778ff821186c4,0x3e3fe1a0a578064d50ff7796585961616596592cd0c620050c0ad7aa030d9215b28fe160acb2aca4511a5770050c9de07f8347ad037b72c5d2c621b4c4415150,0x8cacd23492f5cc45337ce353aecf573e84b26b335b9b4cc1b2d2f335dd1fd1c401930844de094293c3d13019321fd2153951e164f286501934d329f35198fe50,0x71c43cf3f873c599ee6f7fc45181e8c660306140bb5dfa2a16b172a2c4053c5330fbf0052c503e14060c1a9e30d98cdf671b3bb98651deff9658596165965966,0xff28ef34b67a50d427ecf56e9ae5371c15e97389344bec1b960fc014b1ae07ca59a173effc97c7ee9ae53399a82a7f9f7fe4bc5ff34d13319893a77973293403,0x4213f1568d67a3897f8020c1b9ef4b6ac018314f4d10d441bc497c7e97335544ffddffa25f1f858a3ce6327e613f6e61eb80296281f2803061]) (by decide+kernel)
def stopd9_9:=stops 48 [0xfd8022fc1262ff8022fc1222fc12a2fd7022fcd022fc10e2fc1342fe4022fc6022fc108697e57608bf0871fc104397e087acbf0e5045f8658fe0832cbf0568bf,0x342fc6042fc99c217e2223f888842fc64c217e7a63f861842ff81c7f22d1fc8b4217f107f8810bf2b1085f82505fce045f82f85f867822fc10a2fc1462fc9022,0x20a2fc2462fc9042fd8042fc2262fc22a2fcd042fc2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 2688 2809 [0x2896ffaccc071c82bb0042c50bac4b34d1349f347dcb212021673a61599326999f5644071c2b660dd32ecd7e74f3bb9e7f867c73d70052c503e00e3834a3bdff,0x80f963f0f77980b3954573ffa2926161f21991ce3f4b9802ce7198aa00a5bdfff803ae28aa1b1fbfe14059c5101db143c3eb1983317dcc30a3beaf92c4b05141,0x2e03ce15b701bb624e7b73073e44c91520811402ce15c40f9402cc501672a96d5fff803ae54c550d1dc01671500ed8b67130301bae0a7a0d5e41ee20059c08de,0xa68501db540167147787c0052c6b952343e3fe00f383f2e7c02ece88a1f178b980f3905a7cf805d80075d69e261f44bcd65ff13314665ae900bb1477961f25e,0x8052c59fc016719cc550d1ff0075c94fe07cb51df64c87e026f41f02cbc3e6e603b65529fdc02ec161f424ce5fac97980ed9e30d877cca724e43d70052c15ff,0xc550d1dc01d720fcfe5a9eda1214287ea0c7e00eb84a4fe143e151ea86603ae4155d4fe69a261f0be66b314660becc5c075d3f3492c880377c7bcf3e896925e5,0x8c1757330052dae2281a71571140a7f9f765ccf5d3bc052c528c37041970879cf8fe514fb960220075c8579fc287cb0a03ae10098384378caa5b579fc01671ec,0xc8a3bdff02324e79b06cf079658596b0e7ae0296489e621419aba4ef3127f4337661cf5e5e2308d907f2a243281f1ff0d0a1ae0507f014b01f28688ff81620a0,0xa12539f06d316d25a2803061425df850450f174060ddf80296281f30663fe03060d0502ed77e8ae684ac5d7661e34b3b19a1d4682a5e5d9570ca01830add8427,0xaa21a8e9aaa27e6f7fe4be3f779d99ae93a3d425a4d93c1b5c1e200a58a07ece621ff35ca3bcd0fc014b1ae07cba8e9a8f4d3fcfbff25f1f800e38d1274ef0a3,0x1ae80e39057376008591662dcd5e7dde7073114a7cbc32021689266a9a7a6ee97fc071c2b7e7420e498915f9f06db17b3ae00a58a07dff0071d50d28ef743f0a,0x174059caa00a58dfffc74550d8fdff26665016701f1545737fff4d9aecd1ef77987c2ae71f80c793a80f802ce974828ef09e304dc9b01b7c1e580858aff8a04a,0x7787c0052c6ba0fcd1ff480fba03ce41ece9f3e0176001d707d12f358e8ab12f54805d8a3bcb0f92f1701e73a11324ec839f06e3187201f28a3f1407d53a84b3,0xa803ce28ef743f485083e1c174076caa538017616e6d730fa2e672fd62e80ed865c3e4bc1c0300ed80a2929cd837383f5c014b057fc29a3dcd04600b3801db14,0xccdfb3f7482e0a17428e73e3f8377bdc03f505e3f407cde6e80eb908f35753fa03f5408033617157649fd1c10a49cfa3c1bac65ceb802960059c15ff0a6803ae,0x4b26624ffde6ed3a4fd3814fe720e03b5c0a89363f837983ca07c7fc345b986b941fc052c07ca02963447fc0b17a8eeb88a069c55c45029fe7dd89ae2740b6f3,0x3f25e28f4999475ff44a4814f90bf37683f152f114781032051595ff0053c4948bacf207e8a3bdff00de7055c8b837b8d492cb1238c1775c052c93dcc432f357,0xa5963bc3e00a584500f9ae539329989474b4215b993328699d3bfcd165a0512b269388bbca1fc2644c2c1bd62ba4c1906fb1af21f81f35c014b06bfe014f9d30,0x75ceb802961ff28e94b2c779b505015cc402ec1f619bfe8a39031721f66ec402ec1f142ff97f94729799002ec01bde0bd9174706ff1cd3ae00a587fc03171474,0xc7e2ee41c95523bcd2826260df7061cdb80e0ef70a15203e21acd0e624bc59665449a43cd5e7e6ffc978bb90325449a4f4dce3d28e261e0df318526b493c1c0c,0xfe90aa27f98b9713ae2021d01f8abfb94b254cbfe6b971280ff2f900dfb06948b938385bdd140f9ae51d296583fbfe207ca08d451d2c49785749a8b2c052c897,0xa3a52cb07f014b5410d1ff0359815274a20fcace5f5b32fa75cb2c052c68cf7e61f412932fd625d4a28ef2cd7014b01f25e381604c5c1bfe0d19b71fc1c3dee3,0x98064c15f88004b14e509e3bd1fe09f74014b07f35b9a40a8e6aee662ceb9cf3f59a3de44c805d809f91766b98b2091c4c6c1c060df9b7478389bdc11ff0d35c,0x45a898ea67f9a9a0cd4418c4d8ff18972755401770bf950aff5a1c88a04db7014f060d962a17f296587f83a9fafd1c064c04f74bfca1a00a7814b32167520c4,0x49d1d3e5189f1a33c4fc8fc97a014f070d3b983a5968b2d145fca58950d8c921c85113534a9a883fd27dd4856cabf8582b2e9329144695ded13e7fbb504dcb2c,0x71a9d7e418a300c18a27c053c77e3b29ac43fe1a8f34d9ba1f954cf4777d2dab1d29e9a5b3d286889fa67ab400a787471d7a69474382c1f802ee35cbfca5d474,0xc7bad2f1c170c538076c008b8a7402ce0bfcd6203eaf305dc7803ae499d1cf4b600b38770a6803ae29eba5f39600c18d7005dc52ff5513a21c6996279e9d9b8a,0x2eee7ffe3a2a86c7e029e409d49ce939d1c059c31560289fdb651e7ff15c1a4c10059c5feb3307401771ae541f9b7f8029e9780ed84ef3b9b32fc805d93e5bf,0xea4f80bb8a3196e6e315e0d715c43b11aecf305d2f1e8059caa5b57ffe3a2a8680599dc016702b9ffc10744a5fe02ce67029eee123a1c1e0a16ff28801670aa8,0xf9ca029e018323bf2d435dd7005dc52ff0411db99b279eb49be672f9dda50c598060c2b861289f014f73c77098ac421ff0d5999cf74bfca1a00a7805dc5961ae,0xa7812ff1e4939c01670c5d908513e13ce16fc5704bfc018f0200b3801db159e60e87e8b50513a38c5b8d19e27e47e4bc167984f775c017714bfc4513e00c18d2,0x5fe3dde978e0d862fc03b60045c5397fd4d64bc0fb8cca7775c017705014f053401db544513e00b3aff0bfca73c7e02ce2ff84c4e8aa00bbb9fff8e8aa1b1f80,0x94053c2432053e799cbcc111757cb2c3896113c2c8eefadc707c3186d7005dd515c43b13f35dce657ee94bfc014f06880a57e02eed70fc52041d179e679900bb,0x4d7d9cdcc111b00ab83f2ff35c01770680a78029f0c981f92f4200d78a3a029e00a7c24722ef7481fa289f014f0053e18c70a0e13213b35987e8978a10035e15,0xc447d5fd7005dc00a780317144513e3a5dfe002ee35cb50d12930157083a5897cd269349d3e5bfd71b31f9a319627a0e1720055d4e7737fe5d476ff4eeb7348e,0x448cdf1005dc00a78a6b944513e3a59b50053c202726802ed7fa133980a7852c94fc482018b8633c8e8386c84ed26601762ff42b81980a792592062e8f9d6cd1,0x151e5425fe6a09663ff25e0b7d309127071d9e66434634c28387c84aea337fe897a3d261232f3b5993c]) (by decide+kernel)
def stopd9_10:=stops 48 [0x8c0992fe10c2fc6642fd00c2fc607c97e31317fc0617e16630bf1888bf18a8bf5c30bf3430bf9030b70bd1fc22c7f683f8588fe11417f38217e13e17e19e10bf,0x97fc163fa548ff20516f21816f20264bf9108bf9080bf2951fe4262fe405997f20d17f21a16f23824bf1951fe40ca97e312f4bf18a0bf9c30bf137185f92185b,0x1811fc605a17e776d0bf90a0bf137905fc8e0f2fe4706]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1839 1097 [0x8afc74c18c60befb2445fe60b608cd730571a81d30531827bec925e256f613e8c12c91cd18d71bf4a3064c11c6086a8efd928978a772f4b1a56f602f0f5b85f7,0xbf585706d72f175bd7e5f73f794855117e58442b7f010eb814b5c636c57c306554480bdac1fab85e662f277ef26b95bf80bc4d6e4e5f7306f17f9ae60d611833,0xbee9a821a7f12060760308b55184381bffb199797d78ae0c8c20c27cc1fc60f635fee92ff25e0e11b5c637c76328c1930771839aa3bf7485efe2f6f5fe82f4f4,0x3f1809846a005d8042fb315c3847431c647f7d260ceb85f062f7323de5ec600bb017a9a3f766b95c380bc6d6e8f2fb827f121a6b984d84612e2bf1d30931847,0xc3185f8c2ec616e12f9f78525a1e043b83616a831de0571d523a94856cc2cc218578c2ac0acc29c43be1dd0a0c28c613ef0a463ac41723a867573cdb5dcfbe43,0xdf987d830f72b130f318779dfec934c3ac1873bd8f8c758c38c82a227e99ead0826b3d1dd3027d2dab1de0c93d34c37c61b648c35c230d3230cf0619630c7230,0xf3231276b74566246a9e90ef8c47c6236420c45c62264621e310b18838c40c8ae3c2508e26030926b88f2c45de21e33ba18f37d922b96131f22ccbf94187fad9,0x6c3c68c7b9d770c54c18a7923d8910314b18a38c50c189f84c4ec189b9189993b8625e04be8c168999c8f3c43ce1323097d2281b7afd1dc13d8904c4ad50d30,0x899851ef4620623f4ad1effa669e09939d45ec87862de39ee948616e0fa64c5ac8c59c7b128316318af8518ad8312f062ae4252a6284b13058956c49b65643d6,0x712fd68c63c73cc62c8c61c4bd0c7d9d30bb03af1e23d8939e3f318354317f08ac1d12fa77b2d1707aa8ef1fcf1d0c5ec62eefa64c5cd50d8fcb15c2adbf31e1,0xd41f826f423a2acf6014e04c4dc2b310b12f31d1ec63fc6cc2fc539cf1d88c68c633e0d3e991dc0c49dacc66c73d583b39e3a21f89a632e040e8053846326310,0xbfa313b0014e3bf19e08dfcf0e79e8f624c798dba3f463661588b46ce80838110acc43c21a7a39792261860012df34f3c767d327cd218d7831ab068acc69c73d,0xdf1df82211e96cc76c73dda1598eb8c74c1a639e40a08c74c72c63c131131dfbb1473d18e38174320674c31c0bb0c70c2263660462fe0f1d4637e158637611d9,0xc181d1189f800a70233ce7a31ff0ac1efdd0c7edc9c98fb8c7cdcf0c7bc63d6113f1c7895448757bf4b663c4622e3bf31d1ec641c6cc32c7a63ce158ee63c631,0x551d9df8642e321308803f159f0498ad97d92919078742c572131e18a18012c8f7a3ec91061e64190587e09a7820640e39e2f1e132b05dc986783e090c80c918,0xc8bc7bf22e79ec49f64a13f42acfb24029c27e628e159f648963899791cba930d308f39e3b3ec9322b0e8ee0644ed6644639eaf1e190fbd89f824321b0afec90,0x3bf2d98f108477e2138999b1f9cc35c248c45b10ee77e73dda324b0648e464363243191f8323b2b0c8dc263d6131b700538de62be132330e9bfa314b08efc550,0xf9cf32570649e4648e321f0640631ef18e98c70cea2fab22d1f064a6048295714278988c4abe21ef7b12362634642c2b9e13371fccb99770324f541427e262c6,0xa5e5a4632735411dcf4b618a784ac311b022326f1cf326b19338a56cec1190f099d82e24c36c0eb04768f627a193263090ac4c97c3a18b381045750c96c7433d,0xc16938315323de623e0e247133f67e5bc986f8004b081329b194b8efcca4c3a3b819478b6651639eedd827b127d920650e32831dfa327f0e993d8c9dc09597d7,0xea1140db436995585643e61084654e0d191308747db4d5510848771c13d1d040a37f01159cfa9df9951874770329f6be7870c95dec4a324b077e215818b58bec,0x657632b7544aa3a80cacc08d44118e98f32af0ac77010533d21567a3a6aa88424218624746a239398e33c575105f12d2b050a6098ac09271887ec1a3636191b0,0x770d132c3005387df9315f1969874446b99658cb3c1a658e47c1262b600fccb2c5b3d04cb1c68657e1ff8ad47f51d35d13a3d34644c3a5a499618d732bf0463a,0x1932e706a13f1177359e887fc37c4b29567bccb8c6996f908427e014e056ee085a5e111f0c96725b0443b316318e6b8696ea20dfcf6a232db0ac029c65ae04f4,0x65b0e6fe220cbcc2b3da82743262ce08c7447b5107116ea3a907e5533d1ddf4b6accbbc3a65d63d34b67a07e1a658e115c00a7023de2e8969999cf5590f9874b,0x285a445036d7b69983856440e108466060d19230ee8b5d5fb49a065fe0af90474167a3f69034f40cbec023a3b9612cf39e9832434b67a65ce43b316b0997b85,0x8118ecf15d4fda4bedc5a6e296754256320d15d3]) (by decide+kernel)
def stopd9_11:=stops 48 [0xa8fed1417e26ed0bf6918b724d0b7681325fc2685fa0685f87cb42fda262ff8342fc2cda17e89a17e69a17e39a16e91ed0bf48d685f90b8fe4c23fc81fc4c47f,0xa2cbf1031fcd08197e49668bf341525f8e4bd2fc7282fe70e2fc4dc717e38516e38264bf8438bf1d90bf4038bf1c98bf0b31c5f8e545f9a1c5f8798fe19a3f85,0xd13097e4c63f9319a2fcd16197e18a3f9a0c52fcd06597e68]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1626 926 [0x3d1c4d2dc6c944b6accc7c6b98938cc6c7a696cf5581aee382bd16a91d0fccc5c096cf4466261119878cc2dbbc8ae3f2bd30e9a5c893828649c7a68c9184d1c5,0x99b9d18c4fccccc4e6825b473d046199790fa1a87682d9e9977840520d3313215f779332b0e99d4999384beec169d99c44f55910384d3c555108571568cc8c6b,0xd04771215d3cccac233d9a9ef1599a58334719a18ccfc8333b2296b142b898fc4ace24eb0910586c8c2325610e2333319978cc9caccc8c9dc32ff197d8d31571,0xabaa3a7b116ccc3c6b8ec770d33531bcc8cf116cf4350099a7823118fd8cc2c6b8ea0e3a1f823b8689f89e9bf87e62f2210ee1a21c74a78ee2b4a9e3a6326551,0x21a0a1d8731c45b35c34119b785623b8219ab9199f8cdac3a21a2dde4cc5c6b8834cd9d539e20877106676a82662603363069a04a108466be335b08744c72c19,0x3b11dc40222d99bd85621dc57513f33470221599bbaa73c10216f3205f7e0b4fd8e26ae128ee3a65be5666e60d427e23a859e110784d4c2532ef2b1dcd033430,0x267360ce5cee62d225a86285b1325893cc08886c3b83656a8326e43a242b66726578671e338b02b3387110b8770ce0c66fec5a464cc2af5edae99b98334b0aa,0xd9b0499e7833cb2b8f99e38cf0c21a250be264f6c1249ee23d711838887cee398c8aeb9d0e970677e33bb1ec7c64cc676e33b319d79233ab02674e133a32339f,0xe8fc4140dbd7e8ee67e6a86899e3815ccfbc0a4ee23c2d472b77dece47b62223019f58f4885c3a1d3633e719f184cc6519ef8d824cf6c19eb9dc177319419e9a,0xfcd05c2b116a59d551de3d5e3a19918d04d9fc9a07aa1a258b64ad53d074f9d0d02c2bc52794df98f041cfe4cf5c21599cb81d34071a0190ee2b99ff8cfec67e,0x5c0ea342f0ac143aaf133ef038cc9b0482195d8755e07e0ac112f1193b3bbcc88cf6c4bc0ce6c638af1d8ee68563427068e9a118579957b5a0d07d9fc8268368,0x67eee4251ef13319a8678e41a259019d183369344709a2184fc71e22058fb048c9f84c789fa33df1b04ba673e04d0fc2b343b1b0481a1b85799599d8686648d0,0x338578e81a31b5ab31e84d17c68b6cda5663268ae04154766c12211ac1463c0fc563bb4999db369cc6434534bf3d92c5b53d1c344f0af179367f9ec875184c78,0xcfd9aca347b0eabcdfd19ff846c122a868ee335912bcd1cc663284ff79957af319c7123e0f21d4ede644fccfec2b33190e19d384715e3b1dcd1bc663268d611a,0x4db581a4baa0a071e66863609778e4f6cc8755b6092d98f13f06a1a6756144622d9b048ebb469260d23c8d15c6916348706906561a3f84d10c26833bcc9a0d8c,0x1a4b8d23c8d1cc1a2f8d16c688e343308d07c82d4f14b98a18c4cce256b127d88f7c2445622270d9784650c2bb66f8757856241540693ea86646a88d32533b9a,0x8a5dcec978ca3b1f0890eb31a5d8563a08268061599f181033af03ac11d86946bde44857bb49a5b8743347215e208aea1a598bde760915e695e34ab1a53834a3,0xee4251ef467ce04566766040d3ac6c1269ce11a7185788b669be1d76ec134db0ee694e3319034d71a698d8244744699e34cb0ad611225aa634c70af34c31a5f,0x8d7a6b26a060d3fc69f6573b647f1c3f863d0428101158221dcd3dc3b049a7984af1d034ef6b560acd2bc6956469260d8244456919a5920b55c91f1490eb7068,0x14391145b6c6fe1e935591d15443b9a8baa1a329e3de2edadf9aaca2f29ac81a8981021d7e350f26b2ce3a6ab27b511a8585d3de81349040ebb37e6a06035070,0x681a958458a63499407d5cb30c6a4e35230681a8f85529cd43c37e2a9e351b1a4c922d8915c8bc8210810ce8d564d02c62de2fc722d5b127faa0f999230577d5,0xe681e0c5cc585e450ce10232a6135f01d8641a9dadad7e74990474550d1dc2c5369325fe6a6ea9e8ca797386a662d5f1afc9a978d264b14c5fe2b8df9a4c97f8,0xd9eadd3de62f6371c15e9a6ac613630763831e2b04f798bb8c799fc8acd56d511aaf84233f9355b211aab8d54cae626615809aa7841aa584d51c1aa18d4fc25f,0x42341308d5cc242b67332b1ab78d264d5ac6ace1dcb67a1a84f]) (by decide+kernel)
def stopd9_12:=stops 48 [0xa2fd81a2fcd04c97f08d17e80d17e68234bfa468bf341f25f9a4c5ff0345f8599a2fd71a2bcd17b97e68bd4bf24d345f9a2f32fd10fe69115e69117e68b14bf,0x2e47f343f87f8febbe17eb86bcbf4391fd704c97eba117e2023faea45fae4c5fae0b32fccb47ef03f781fcd282fc4dcd17e692fcbf35f0bf0cf345f8d79a2fcd,0x2a4c5ff0545f859aa2fd12a2bc20c77d43bea1fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1381 3420 [0x23599ffc16702affe51541572965bc7803ae115a67473d2d9ef1dc2964d0075c15560041cee3c45420a14ce08f7ba155ef1d042672c568a231e5108230063c2b,0xd166926661f3aa4fa324ade43dee5638561b3702718655cea7cd566b335b9814053071e23ffd4168c6fcb6cf50a8a5b114ece52cf48fca09ef2d73b7e5b14f1e,0xc74b8f126ccffe0b3affe20045dc337522d21e12cc4f78031e17ff06fea6ffc9823a2c780538089cafffc045c5b154f7b7e151428548292669d27699688e617c,0x6b8ed666215434018f0240a3b23ffc11d163c029c05ce574022e6fc1158031e17ff05d2cb6fc2d4757bf4b62a333ff94eb533df8f29ffc6fc423d2db3a11e508,0xb984f301177fce3f37fff28e9bf89bf0010724cc40053801b71ffc288b137e1c47bd38cdce65071ebb310e802cea884081a79474a0515d415531e1fe2750063c,0x5f318c2cfff5153c102414823b890ad9d7e6c330ae8843b8aea0881045710842b0063c318573116c1c78840a46211ffcb6ce83882315ca27bc280c782ac4c44,0x6c3827bdbe6e3328ea102a9bf8df8710ad1bfa04451d28146fc1c789066268e547b20842cc0fc560948fca3a5028031e6740851474b571028acabd145b4053de,0xba3214e753c04ff724ae63de3dfe158e1986cfc011781963215e30ea0a035aaa5b3d3de2158ee5008bc8656c28747db55a013de3e96c42b67619b1cc2ba211e9,0x9eca65d44aa3a5104f5d3178aa08820d84befbc56a44ba08369427d0a8a14288a2c2882a148a92a4b2fde556581178a2bc674280c0285fef022f05050bc449d4,0x7bc079c698aa5b3d3de2158ee2a6908950907573324d163de3e064386e01e7059ea195b14579ce876b80a1a2b1dc5033a8953152657301d657c3b4c535ca118e,0x9809e91cd20a889fa67ab044d67a3ba1db6f4b6ac771d29e9a5b0442bc7cd1e91ce9cd7a8acb75106fe0803ce44cb5108a0515b260083a2e61f9474f79317a0a,0x92061e98e75c925771ef1b4754196f02bd6041466b554b67a7bc42b1dca01878196b209c7213a828bd6ab45b3d15e4e681279894565ba8837f11447a51598f8f,0xc32e601db059e832d628af784d9c218e0ee363d00b38571bf0741580c78059caa5b576fc74408031e0059c9588743b7c04dd86fc28bc02aa21442f45bc8accb9,0xc21960eeb16cf4b566a133c11757f92fa5609371c15e947c3c68e2184dac1dce0076c504552d9e822158ee05825dc8aecd4b2350059c5e9a49a6c7bc7c2c870f,0x415140b2d278254ef3b84f6d24d46257f7bddc6d3c069e197b0afb84dcc219e0eef050a1428165861c95d8926f9da27ae9269f12bdbde58da58d19770af984db,0x16cf456804a118b2674992cce666b8ea0e3a515a29c4137fa4c9661f8df9ed4dfc562f042852d055bacf7724d5625830f89958e2386d4c08be197f0735e6efbc,0xb51d3d88b78994ccf666b8ae5159400bb0022e1]) (by decide+kernel)
def stopd9_13:=stops 48 [0x445fa5da22fc845117fb077d888b7d888bfa03bd01fe8222de8222fc4a47f129445f88e8fe23a88bf341445faaf85f8d7aa2fd504c97f09517f49517e1f2a8bf,0xe482ccbf601665ff00b327c5d47f7351fd1282fc4dd117e892fcbf45f0bf0cf445f8d7a22fd10a2fd8222fd104c97f09117e81117e88234bfa488bf4498bf0b3,0x9f1ff8642ff8202ff804697fc2917e5723f8598a2fc2ce317]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 1316 3446 [0xab0acde5c6eee137a70e8bfd37f376b1ba58dc7c00ed8442b37a3546fc5e086ee618c5ac4ddc8e1de610877a868ac0dc0c51891bcf8de6c1bb38dd1c8745e094,0x6704df0c6f7e00aab0e9bc1843b9b9590ae1ca7116cdeec2b0dedc2b377f54c71dcdc9c7a06f6615a31eaa1bbd90fa5b376f1ba790ae1ca7116cd71586f5e037,0xe21b20a85e7559f224940d507dbc11836b6a8331643a08a2db600838273d50428bc2a887737cf5434661c215edaed4408421339be58df1d51d0041d51021081,0x1bf584df9c4fe07ea0a192e8a0df8d6d4fe03ae08c01670aa1a3ba0101d76a924fe3a077f837df1e8cc3aa08ae2113f9bed8df5c6fa6a8e86821020a38ce09af,0xa227e99ead003361d42e471d7a70061f1b1a389e1d0f0363c137ff08ad3389bfd8dfdc6331dcdfcc6fa60d37c71bdf9d5504a78033637f30e8703e6fde0401d7,0xcc3a2b38371c198e0bc70560e09c704611c0f91c0d8e05c231982172885a70e9d4e7c79258712839591178e04c701e1b5f1a331e15fb3a1e0e2d9e9c058e01c1,0x856470d9d4a7c69258b12858074c44661b6301eb8664c2bfe743c2cee09c2184801d32c7a4ce08e0fc70762f99beb803d717726fe637cb1be19d55102153c0df,0xdafc3a020ea8aa228c43a09c1fb1e1bfd913f88b626723f38671c3186a0a01070e9c1db1e1bfb91bed89fc167385f070b638571c2990709e384b1c23812f98a,0x54c787e6ee6a826b8ec4215434019b01c378387096381b237e713f8d3c0e1ac08eb381b5b95c50022e42a5d045600cd8c7cfe0020e1bf0e11c044e0e05c89fc1,0xf2d9870a647086a8704634dffc00db89fd0e88e21c710610083838817bd1c3f8e1ed51d67384f1c0f8dfad50059c00eb8121047712069e70eea8e81c39857505,0xcd8630dded5116ce15c704e27f29e9e288c45b579fc5d10710462b9c4b84f787126019b0711e1386f09bbb8045c16cc018747e84ccfe71161d37f3863008381b,0x2011402716638af2427156158eab8ee2b038a71ef0377f54400cd8e01c21d38a313fd454f18c15637c11dc4856ce713e389b0e8843b8aca3050208ce21085600,0xa3b510fbce33c7196a8ea102a9bf8020e385b1c19aa24208ee240d3ce31d51d038c30ac46f0605c019b1c058dfbc07e2ba79c5f8138bb02ce08e81c5b95c066c,0xac71ced738e303be871be38db080de1c13cc012daf3483c9e88aa1a3b9ae6fe2e8ab1b67a1cd756e9bfa1126fa25ef13d2d870be3837215b39c6b8e34c088b67,0xd10e3bc011390ec0fce42c3a7a0720e0089c2f0437f04e3ac72061d38ff1c7d906938f75434f4e36c285602350e39c518842a8ac0227204024c1c38f31c778e3,0x917227391b09d857d078781028391708110ce63a0b22fe4292447e199f0e8ac88dc1a3b8bf8ccb8f6da038f31ab3471be1580538770d15c0fce44c3a7a0721e0,0x9c9faa3a2b15ce4ec013795439375447266a82725e18cc7eb9c958759c2335c1739275410d1d9c9187502b23fa9ae21068ee63c108cd7113f31e2e723e1d1203,0x5cc726ed71396f1cb58e59cace58c725e395f072b639571a72a677394f6fe1bc58a51ca072823e71121877bc0e2b8668dae729639470ccb8e50d6dd0f131466b,0x72fe397b1cbb8e]) (by decide+kernel)
def stopd9_14:=stops 48 [0x4e3f0b38fc29317f19317e49317ec1317f09313f91317e81317e11a98bfa498bf0f94c4f8d88fe7923fd81fc5647f3c71fdb447fe028bfe118bfe048bfe0c0bf,0x3f8568fe15a11a5f8838fe20e11a5fbac8feeb211a5ff0a84697f49417f3a917e28a3f95b8ffc263f9638fe1f228bf0f98c5f920f92fd807c97e65e3ff088fe2,0x805dcbf749405fa00a52fc235417fc2e11a5f9e58fe672]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1315 3641 [0xe73261be8158ee072f603f2a762e2731ea8e8ac6331e81004460398b068ee09cbb8d739872c7a281cc19c59402ae56b4a15d411dcf4b6239730241f94389d8ba,0xc39a71ffce4bc3bf820a54ebdf51c7945af350e68c5b22370e878d839bfab044d48ee878bb7f563b8e9ccf8b6688e5fc2b88a09beffed79399b003460d39971a,0x718c3366d739b71cd9866ac735e137b5b0f1f02108e6ac0819d2f9c771a646901475ad2449e1c5f0cd782bdc2b224b068ee00a3866ac7b6d6fe9f8221068ee1,0x37f07918e7dc73e639ef1cf58e79c73c6d739df1ced8e75cace74c739e39cb0738e39c31a737e7739bb08b3b3991d2624a5d2b44b1f2e2ce07211f78894c3bee,0x113777f1108347748e81d50e80c4fe739e8ff7f2c66268c8e8025bd15d3808392d970e64592d59a873fe2d912584e0c1e4e0409bfab74f5c49371c15e9a73f61,0x3a28c4744e1d35ea088b674460d41c1041a8284ff1e6b9d0f8752273a1b54138763879588fc0fc39e36b8877a8696c139ab09da3a171d098e83c741611e86b87,0x1d218e8fc7466439d7cc8b930e52c959e58c970a75c744e81c1a6b86ffe94623a3b0e9af50445b3a370ad01d198e335ce8bc3b4f1073ce16ba39cf01d158b60b,0xd50445b3a5b0ad0044603a431ae74ae31e741e1d3a5338324872369c9d27aa1a01118e7bd5123a3f070e82c118ec91243fb524421dea2b2d9cf5aa2474963a47,0xfd3a771d398e9bc74d62b66614acd2eb813afe9d258c79d0b92b924197ff68c9d338d73a630e8ee239f75410d03a5f0034641d238e84c3b2429569494663ce7c,0xa0b0462045515805ce409d3d8024c1d35aa1d478ea2c86a20012ce8dec88aa1a3b9ae21d1f79e8735d5a00b9c3a6fa750e3a831d3f8e9ec55ccc195965d6fe75,0x4cf1d03aa70687426102017385687675063a7308ea8c2178e81d4f802e70711d07aa09d4d8ea5c379227526a868e9d458045c85623b868274fe10e9bd53d37f3,0x8ee757e3d343f2d9e8aceaec2e8bb9a4e0af43ab70e89070e86c72367fe4be3f431890813edf4b67566159d57874d1dce85c37c4751e15a15cea1c74ee11d558,0x3adb1d6b840b589cb83cec75a63acf0351ff8ac4ce47e62257084e4c00960f377a5b1dceb2c3a758e3d344838743e391f092f4693a389c789e1e66f4b6758615,0xac897c7a01278ebdc84ea0f475a698e3189e323e069e8139d798ebbc5191f0093c1a08eb4c7bc231da38ef50d2d8461d7583443b9d6785675ce3ae354475be0,0x899591318363e038ef4ec0c1ea67413f19e2b8f89fa67ab1499e1d7f9027461710f4f07a58a31003060e47cd0408c7678ac147c6a0868049e042281b686d3afb,0x1d8d8ec5de9d8983d1d1f0502846789f8ac533c13a70b81eb60f571d878148c43a11f34ec2c0085aa47d580e38b67a09d83843b88400e39d0a25c4e9e010b12,0x4ecac08704018323a271c91bbf3f9ab2f263e680c190ad9d93bbf0ec8c763e12f6474018320a26c4ea6efc945cac899c1a8060c2c0e13af09d5843ac1ec60f5f,0xcecec2b100053aa215891ae11f41d9b8b67a014f90ae014e1d2f655814f99c44f55912f84edc1ed655108571568d67a389d98012c1ecef4b6aceccc3a765e3d3,0x543b670bb3847a11804ae0ed8c76be1002e63b531461dad8ed5c85d9c76a60f7b2d73b4f2b8041e3b4b1da38803c00b98ed0c767e04766e3de76563b0b541116]) (by decide+kernel)
def stopd9_15:=stops 48 [0x57a0145f924057b0405fc2405da0e192fdd35017e80b24bf406725f89f8fe27e80bf406865fa03d32fc24c7f401265f8788fe1e280bf401965fa02512fc5dc7f,0x89f8428bf8518bf2508bf6108bf08f1bc23c7f4b71bc694772311dc8c47f0951fccf47fc9f0bf1590af2131fc6147f3471fc51c7f40a0bf41f0bf0cf405fa014,0x11b8fe28264bf8c1325f920992fd804c97f09413e19f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 1185 1497 [0xe67ea59c0924c00b58edec76ee04076e63b6f084086710038c689e132072251b541fdb544012b838228b6da404ae005cc215434770095c76d642753f92805ac5,0xc8d2f1c6b07a773e3b9b003ce7401db023a23b8b1dc38ee5c077263b8f1dbf91dab801973f32518589e2c4b1dc58ee1cae00eb8d52c3a7188ee0c76fe3b67002,0x76c8059c589e2c4b1ddb8eecc1e9dd79fc90eeac774e2c4f16258ee0c1dad8e994fc48e81dd1aa07e5b3d15821a3b81b03801e70944f89d7c0176251f113587,0xdd3aa3ace0777e3bbb1bf58016701d178e4ac70fe387b1a938d48c68a60c83c145189d8c4a46226f0f9390e3786b66744b3b2fbcaa96cf401db5456215434770,0x82014f8ef8c00d98ef7c77b62d9e9deb959a84cf045d3bd3190b8dc7057a779e1f2b1a73cbed2118801b3069de183bcb1de38c84d5006cc77860d15b4623bab1,0xeaa7bce8ccaa2345706436402ae02e6116c55101e018d70e23de77fe116cd73bfb1dfb811df98efbcce77d6101df3842006cd50038d4f00c5c1a2b0e1df38343,0x97d3cef8c2006cd535c34f06c782e3c072a804464018b845663d190f8d102076de17971cd2fac822006cc2b0d00a7c2400d983878260f03c78163c07204effda,0x5cf0dc07866006cd519c35cf0bc781e3c2b08f09c3b8acf08c783ea88f02d50068c1df584562ba345f0882704edcc2f3639653e926b9a7bd0ac11dc343868b60,0x46016b0009d8f782005ac54cc05f09b7d47896a9bf9e23a9c04ec7bc110ac77005ac8f10c84e8be322b3c1308b62a88f00c6b87006cc77aea8ce787e3de78763,0x8beffe7bc11023b802ce1594558ffe7148f7c878b63d7c67de078ae27f5603ae2d93f9ef158ee23de00eb84a29c4febd3c533a028f13c202d629c7de68ce5664,0x5b3c730ac13f0d1cc89ce0917b65003460d3c4f2b2d9e9e37959a84cf045d3c6b1a378dc7057a69e338e197ba51e318388e8ec72761f79a3584c8ac02ce42b67,0xb4c64663d13caf1e558f29cacf28c6c263c9f079363c971a7926773c8f6bfa79163c871e418f1fc1e8acf1ec1a3b871dd7f443b9e3783c631e2b91e3b85529c4,0x5991db5cf7fa712637ab1b718d87dafebb82388f2b361b1e658d3cc76bfa1cd7562e9e618d1fc646e37d3cbf1e5d8f2dc7966388b1bd38db7c6c2e347b19b58c,0x8603cff1e7d8f3dc79e6d73cef1e758f39c79c6f43cdf1e6d8f35c79a610712e0debc6dce0d88c009634872323f1e88aa1a3b9ae799e42751b098f423109a419,0xc10dfc0f44c6b9e878f01c7a16a88f4f35c2b1dc34e90c7a0e3d0320c91c796e3c8309e9bf9e6984210aa2b03a3f04600db91e598f1fc0126348b19b78cb6c64,0xf4f4cc78163cdf0ac7711d258348f1e5f8f22c20884f40f4bc1a7a563d270879b610856748e006dc8f2ec790e17fa6fe7a4600c5c27a07a3e006dc7a363d170b,0xc79ea38f50c192789cd70d08c02235441e96ca31d98e6bd4565ba883d331e8991e098f7a0045c69268fcc92c0a0d35c47a7edfcf4f4ec781e49dea09e9b9028d,0x9c25fee4796d981020db3aa0cdbaa0025adf4b67aae0d3d530eab4ee80d25c84410f53c7a966768c4211ae00d1838ec3f1f4b63198f0e5388b66b8ac47a01118,0x84219c02]) (by decide+kernel)
def stopd9_16:=stops 48 [0x3fee1ff70a2fc38c7f0e3145f9178fe45e28bf705145f9658fe3da3fba78fe2923f9250578a08fe1a63fde1fc5447f60a0bf137605f8a1fc7247f1f51fdba47f,0x1fc63c7f2191fc9947fe231fca9c7f1df1fc69c7f1571fc2747f21b1fc5a46f1691ff8846fe1f1ff8747f14a0af14a0bf9c28af137145fba88a2ff86c517e3c2,0x1d0c7fe271fcf447fe25]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 1609 1646 [0xe4053ec74b9ca3e809f4b63b9eb7874f5ac7aad08427e014e1dc4bfec16df89795739c7a027d2d88f59c1a3b9eb18f5585b3d03f0d3d5f02b1dd2f51ead8515d,0xae642754fd369a2ba803461d846338ee23d1596c3884118842b154100abd50068c1a8571177359e244e64706170025a7f9f401a32b31270e8ddd8f4d42102014,0x84ae3318ccf533dc9ec58f61c7b06f4f5fd3fc9ebd9210094ecf1a802f6300716e18a6bc08963c3ef0d1b6f0ce58e99053e488a06d8fb6fbc42005ec7aee04a7,0x63a971d298e60c71fe38fb7bc0063c601e300b1a5bb62dd707b4e3da35b3d9f09ecd9023d971ec9916e58f63c536628af13e58964def0018f0db98d19cf1d12b,0xd71e9a09adf33c4a0421ea383d072472061025bbe129b7145989f3c4b2ef7800cd86ddc68ce9a7993d2d9efa8ee197783daf069ed58f5d40907a860f40c90753,0x4e8ce922b1f780d18022309e8999fae228443373064ae7660260b79c96e919de7de3b9edb8f6cc04460f43c096cf442074ae39873fff7896f1874b72c24e0a19,0xf45d1f96cf41a821a7b8e3de3b8d3d7a7b8675022042178877301f47e5bd629bf12cd8f7a1dc1b7f5419e30734829ce6d552dd3fa7bc773dbf5434677c8f6ec8,0x1770317247bae1d45bf6a7880f74c7a33be5aa6719a87a3647546c79c85bde3b981184b7fcaa5bc7fa7bc773dcf543516fd8574f5ae49ca43dcb1ece92bde63c,0x8f4f79c08cf58f78c84ea9b26d3409c2287541158ee09633581a7b535938ac773ddf1eed88a0c519ac6eec1a3ba03171e91802edef4eeaa5b3d10290802edef,0xec1ac6e1c68cf7bd3df33a7bde0d15c11dc142ba46b3c228b07bd6437d4d72318624e0e6b35210219d9e119acc0bc5c06a88949c40960d042281b6236aa88771,0x1acf15c770467a228f0966926a93e03000960e20074c0874359a7bfe3dfb54d61ea58f49c2b3c171a5b3d158843b81efb8d89c0214e38a2dc4fbe259f1295889,0x1856cf87de8aa0d41349f23de8dcdc3b87c363e1705c26029cb145d89f8c4b46252f113f810dc58d19f31c92b2cc5d334c81f098f83de9f05a6c9d67c0e05029,0x9973ff158981b874b84c24e0a3d3467acb24cd127c560f89c0801d307a9e3d2b01e0d83aab1d318e64c7226389f1c4d8d5ac6ace349f065c604c0cc6970b91f1,0x35d5a010068c3b8aea27e694647acf10055ea9bf8acf89c7bf63e2f0a1dc110462127a8ad16c6335a0e00d181a8cf428f434a335a03f3be316cf411dc4474ce3,0xb9f038f7bc80f91c7c861dc068c1efa88d2ac3e803460f8ac7bfe04115400a706d4770068c23e3f1f1d810694e1303b05c363e371f198a73c03462758e54cf35,0x43b9ae7ca642751b178f417bddf5fd044ff1eee7a207c9ea8acd8bc3b9ae7a84567c9611af543bbbe9e999211a57832e70ecc0fc170f858a54cd27c5e147bea6,0xadccb27cce010410fa2bcfc0096c609612e23114d8067fcafc8ac8a4c7a1a33ee1d9966d8843beb9f318f97c7cb63e577a8104e29c1bdb8dbccacd8cc009613d,0x88783e12138b31c5784d90c6c7e013053182784b8ec5c6edfcfa1c7d06136371f3f804f9ec7cee45c563e730ac8a7c20089c1a340657655e998666293e6f1f35,0x9bf8ac4c15c3a5c561b60a1a0b1e9a33ee57265f9dfc10085813c23088d91c22e3f3a2b22a30802e75b34681d3049bf9f49856017380fa3c1a7d162dba23d370,0x73a08420e094ece8c19cffcb91c455e1dc685c2b22ab1e868d098765b9b680f4ec834f09c6fe3a6c6e1305b05c86a7113d56452656e65e9a8785e10acf09c6b8,0x4cabc8cb321fa138bb09b299dcc1ac25cb6dfcfaad51589b278773ea75435172b840126158996a43ea316c65b903f1dfc567d3e0434fa6c6fe3b8804989fd3e9,0x4247d7e1dd66c9e1dcc1bc172f823fb115980faec5b22ab2ad32c481e1d87747d6ea8acf0dc8dfd1c5f83657023ae91f598763e5cae00931ae343603eaf16c68,0x774ff5c36673be8246ba1d5626cbe5afe8238c706cc604d7107d9e3ecb2b365f08347777afe83ae08acfb1c1a3b9ae20d77d43b88f1dc787e03ec3069e1b8dfc,0x1ea5626fe8d74]) (by decide+kernel)
def stopd9_17:=stops 18 [0x73d1fd2e47fe291fc8547f17b1fc4d47f4ad1fc5e47f24f1fcf0f6787f2ab1fc3247f1831fa60fd307f7371fc8a47f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 558 3223 [0x49ef158e3d8013b0d13851dc20e637f3d158ee009d8687c3a20ceb6812b35c5d3ed320514df40e33c7196358b1ac38d2dc8bafed44237fa8acb62a868ee6b9ea,0xbde698e565f5981759009f4507c6e01043adb0af79a619597d6602764026259dfcf78acfb8c009d8fb7c7db6b67dae141f1980410eb5c284d2fc25f598a01312,0x821d718509a678d32cacc9ec64eef5987e4efe3ef0fc0caddcfbfc7df63ef709ff27de63de2b1c7f1ffc68ac28f610771f778fbad6c419c7dce1550410eb7c2,0xd00e31ff27e2ed7dfcf788721c0d19b5c3f1321a1f1f87851fd6c41edbfaa9ef9fc4eb9c21193f9d3de2b1c835b9fc68bc6fe7bc43b8acfc2c4fe7e0e2dba2aa,0x8fcfc8fcec84d35c2650e3f371f998fcbc7e5689a77f3de2b1c8b1f938fc8c2906b620fe03e3b02159d75b5c442b1de5e2f79a69959941bce67dca0fc7c7e361,0x90c1e9fa78fd2ce9f218f6cc1f894e69c6cfcca2ddb3479f5241f61a3f7a21dc3468ec3a211eb61c1469b64844521c8420dbf82acfd1c3a7e862d9a07c7e43ae,0x35c71a635ab1ad38d39c6526eb987aceff5154567a2a88773f5b54351ed20012610d238524c21260fd5c2fb6211e03fdfc42b3d10ee1a7ea637f366b08049846,0xab34dfc1174fdac6536371c15e9a7ece149b084d8f91c7b6e0f00dae2a868eeb7f5504d3ac8ca5c291fb18751ed221ae349603f5f16c68ec292e109701e9f80e,0xe6bab174fdbc69ee37d048d3cc1951b5cf78b1eaddd5f5fd16b9ef158ee6b88f7bbe80]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++stopd9_3))++((stopd9_4++stopd9_5)++(stopd9_6++(stopd9_7++stopd9_8))))++(((stopd9_9++stopd9_10)++(stopd9_11++stopd9_12))++((stopd9_13++stopd9_14)++(stopd9_15++(stopd9_16++stopd9_17)))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 stopl9_3)) (LA (LA stopl9_4 stopl9_5) (LA stopl9_6 (LA stopl9_7 stopl9_8)))) (LA (LA (LA stopl9_9 stopl9_10) (LA stopl9_11 stopl9_12)) (LA (LA stopl9_13 stopl9_14) (LA stopl9_15 (LA stopl9_16 stopl9_17)))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:834=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 354 354 834 0x3fffffffff 0x4000000000 (ofL [0x4000000001,0x40000000010000,0x100000000,0x1000000000400,0x4000000,0x40000000010,0x400000000100000,0x1000000000,0x10000000004000,0x40000000,0x400000000100,0x1000000,0x10000000004,0x100000000040000,0x400000000,0x4000000001000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=834) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 48 [0xfd10fea87f5c3f9a1fc70fed07f903f8c1fc20fe087fb83fb81fdd0fe1463fac1fc2247f14f1fc40fe1aa3f85d8fe2de3fe21fe00fe187f643f901fff0fe007f,0x270fe26e3fa5f8fff07f0cf1fc6bc7f143fc61fc90fec07f0991fe10ff907f403f8468ff487f0f91fd30ffc07f0b31]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 2053 357 [0xdc2d6092bbe964672732cb0a5894f7963b88a8b2dd43e4adf3499fa59614b2c0a5852c29659658596596587f965332b9942efe51297ef2cb2cb772967f97e94b,0x52fde596596ee5f4b81994b2124bae59614b0a14b2cb2d77929673329ef1dca58ac4a5cfd2cb0a59622968b11658852cb16d92eae75b342dfcbe8587bcb02c2d,0x2d165a2a2c2a19f9639f4ccb49f4dfca7bca33b252ddc2cb02cb2cb0b04a2929ef1dca34325fa596165882c2965965a0d72cb2cb18494f9c3cc84921642efe54,0x1448b1289404a25158507765986cece7e649c9a7285bf944b53deaca7a5a9af5f32c9792cda935dcf79446f31344bae542415594b408a694777f9fa5a4511514,0x8b2cb452cf7abce5e777307c67e732924be93f64fe92c2f7f2fd2a7cca5bb94b85e7be652cb792967c497de245451165a289411617deee51ae92fd2881122822,0x7492cc772c8b24bf50145151554514b11289625a822bdf990749392714a433e9bf8ee5906494bf78228ee84288a289625565be3253dfe942d14b458845a2968a,0xa14b2cb0a14b2cb2f5cab0cd466ffe9ef2fa51dc2cb992445efe14b0a5852cb2cbd72a953e96596596590f30129ef1dcbae5fa151508b454545965894f795329,0x2c2c2cb2cbe4ea190bbf944a5fbcb2cb2ddcb13e6ff3d7b99eacfc6646c95725d499926ccd25299ca992b7cb11252fd2b43259659659659f330129ef1dcbae5f,0xc34b532e0c94f5dcb2d165a288a5a2accca79ebcd11124b494925cc9af27349f1282ca6535fcabf29b4942dfcbae161ef2c0b0b7711e75b48587a55fe5d2cb0b,0xbe647c93b2564ab37642b5727a160ee9dc9aa9cb012ebab252cb0a585965965a219dd92bb3f4dfca7bca05999e0cfc6643492b251c9632634893cdd329fcad92,0x55a4d5ba59b96da5d997c25145bf944b53deacb27996a6be0cd3b961e9601934a1505dfcf4ba9ef2d412c74cfe6582146399ae51122c1450a8a66eeea859e3cf,0x6645c93f25bc98b26a49c92794a0b22b34e352bf4b572ec013e9bf94f794c6249e653d772ea22c2d05a852cb45863313dcd5acfde647c94f25ac9892acf59077,0x3dd98915217bf944a596b73296ee52c21e4a4e496126449ad272cfbd1694e2547955e56695de744963e5bc97625fb98464a5fa589a4b2cb0a5a2852c290cd235,0xef37f3d0a258ee1614451614ce6533115f2cdd127a4bf934e4eb93e64a7a5fbd58956c34b2f3a2cb5f2ee4bb18c94b2cb0a581614b2d9374cbef419b0ce4e77b,0xed98596ee17b4494d27bc2c3d2c472e85450a1520b2cb50f3440492328ac93364e193e6507915a655b2f2d44eb52e04bdb3054c5b3214fa6fe15dca59ab4967b,0x7bc772eb9bffa52cb2c29622d1614be6a0e70b3d7992f2830e4e493e2510947a52f9f7ac12c04b232d0cb5d2dfcee72ebcc092a5994516fe5f4359bfce06650b,0xfb3ec94f78ee59ae053ddfcf7963b8596142cb055316674332024ac9744d995bf816daad2bacb4d2e1c9aef64faecdd252cb219a7cdbe72f3d79fbcc95929e4a,0x74b253d778ee65899e668e92cbd4c8f9ebcc9b974c7904a7bc772eb9bf97e9658596169266eb3979decffe647495325d499d21cf2b2cb092dacba526bbf7323c,0x2435dfb4992a6679a2269d942dfca25a9ef56535c772cf692d1590b0f4b17c9a5a3a8935cdfca7bc413cd1e69c67373bf9f1cc458984a8d3aeb3caef2c2cb2d2,0x526ac9cd290592965a412550e5599d75ea7ded4cb9b2ee4bdb2fccf75252fd2c712592a6679a2269d92821c10411fcd7e631333ee608f6929f4aa93aebacab69,0x42f339998897d227c48ab72b8ceb8bcb2ae119f4e6679a126a59aea7d37f1dca7a5252cf7de50b452c2cf7f8f2177f2a292cca5bb94559bacd4fcd111256497,0x6a165870cc8792624a993324db93da506949b49746604922092939564cbc66b9eefe596595ccb0bef0aee5bfcf2e7f3323649e93064d093ae4fb9d72fd405145,0x66809a726be9b4a4a14f79e9bf950e9ea621166511273a39e1cf5e7db3457c9f925a48e453c957e56f960e599969e55bab253d778e67bc993e67a9a5a6b89b32,0x9a226a49b1a6da9f4dffde53ad92967aee6fe0955443260ad4d13cf5ca9f3489f9d7cf3e7c732c439a444645299150a56595d6589967e7d2bb53ef0778fe4d95,0x3284a99a6919ab66cf9b8e5145bf9453bfbcb535e6665a17259ff2161e9623936a208e68be61533b99eccfb668ed94984a52656c95f2590969a45de479eba65d,0x208b0bef02464aa92ea4ca9772f5fd2cb040bde20d668334b731ae6db3a9773cb9f5cffe6464a3164e9911291273295295d658596665af96fe5d1956f5cbd920,0x52a52c72f1c8fe489af3bcd7d3ede93bf94f794d72967aee7bca2aa08828abcc20661ae225efe24a4ab33641dd429355b95bf816d8adf3910ee1b374d6b3edd7,0x677f3de2b95a4d79f26c39f6f9911bf86334b731dca13f3ef3624b3fa50c948e5389d7f44024f4ab35e435dc129ef37fd72fd40ff3236624213925b498d26aca,0x54f79477dfc51ecc01f30160209db32c57bd039569ecaa53aeb5c940b63]) (by decide+kernel)
def stopd10_1:=stops 2 [0x25e8fea07f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 67 1183 [0x710a1d2ad48904f78ee5d72fda88b3479b4cd39cd44cc5633e599f7310ac9472ca1928dca652a34ab7297493df074c8f33148a889b3e4705910ee59ae52cf77f,0]) (by decide+kernel)
def stop_d_10:=(stopd10_0++stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LA stopl10_0 stopl10_1)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:50=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=50) (nx:=stop_x_10) (stoph 27 357 [0x29659659659659659659659659659659659db252cb]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9478814428991271680
def wit : Circuit := ⟨[⟨.and,[0,1]⟩,⟨.and,[1,5]⟩,⟨.and,[4,0]⟩,⟨.or,[8,5]⟩,⟨.or,[3,4]⟩,⟨.and,[9,2]⟩,⟨.and,[1,3]⟩,⟨.not,[12]⟩,⟨.or,[11,7]⟩,⟨.not,[14]⟩,⟨.and,[13,10]⟩,⟨.or,[16,11]⟩,⟨.or,[15,6]⟩,⟨.and,[17,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 16) (p1 := 50) (p2 := 51) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127856__k14

theorem PEqualNP.Outside.V_meta_127856__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9478814428991271680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127856__k14.upper, PEqualNP.Outside.V_meta_127856__k14.lower⟩
