import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128103__k14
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
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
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
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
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
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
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
    exact ab2s_ok ht hn nk br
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
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
def g_bank:List (List Nat):=toC16 [0xaaaa0000aaaa0000,0xc0c0c0c0c0c0c0c0,0xffaaffaaffaaffaa,0x5050f0f05050f0f0,0x5050505050505050,0x3030303030303030,0xaaaa0000aaaa,0xffaaff00ffaaff00,0xf000f000f000f0,0xeaeac0c0eaeac0c0,0xffa0ffa0ffa0ffa0,0xaaaaaaaa,0xcc00cc00cc00cc,0xa0a0a0a0a0a0a0a0,0xf0a0f0a0f0a0f0a0,0x4444cccc4444cccc,0xffffffffcccccccc,0x4040c0c04040c0c0,0xeaeaeaeaeaeaeaea,0xaaaaaaaa00000000,0xaa00aa00aa00aa,0x4444444444444444,0xffffffff44444444,0xffff0000,0xeeeecccceeeecccc,0xffffffffaaaaaaaa,0xffc0ffc0ffc0ffc0,0xffff000000000000,0xfcfcfcfcfcfcfcfc,0xcc88cc88cc88cc88,0x5500ffaa5500ffaa,0xffaa0000ffaa0000,0x50005000500050,0xf030f030f030f030,0xeeeeeeeeeeeeeeee,0xffffffffc0c0c0c0,0xffaaffaa,0x5555000055550000,0xcccccccc,0xff30ff30ff30ff30,0xffeaffc0ffeaffc0,0xffffffffff00ff00,0xf0f0f0f0c0c0c0c0,0xaaeeaaeeaaeeaaee,0x5555555500000000,0x4040404040404040,0xffffffff4444cccc,0x1010303010103030,0xc000c000c000c0,0xbaba3030baba3030,0xafaf0000afaf0000,0xffffffff4040c0c0,0xf050f050f050f050,0xf0f0f0f0,0xffccffccffccffcc,0xff00ff00cc00cc,0xffaa0000ffaa,0xe0e0e0e0e0e0e0e0,0xff50ff50ff50ff50,0xcc80cc80cc80cc80,0xe0e0c0c0e0e0c0c0,0xaaee00ccaaee00cc,0x3f2a3f2a3f2a3f2a,0xee00ee00ee00ee,0xea00ea00ea00ea,0x44004400440044,0x8888888888888888,0xfafaf0f0fafaf0f0,0x3333333300000000,0xffffff00ffffff00,0xffffffff5500ffaa,0xffffffff40404040,0xbbbbbbbb00000000,0xf0f0f0f0a0a0a0a0,0xaaaaaaaa0000aaaa,0xffffffffffaaffaa,0xf0f0f0f000000000,0xfc00fc00fc00fc00,0xcc00cc00cc00cc00,0xff00ff00000000,0xff000000ff00,0x5500ff005500ff00,0x5555555544444444,0xffff0000aaaa0000,0x3322332233223322,0xffaaffaa00000000,0xaaaaaaaaaaaa,0xff50fff0ff50fff0,0xfff0fff0ff00ff00,0xeaea0000eaea0000,0xff00ff00ffaaffaa,0x3300330033003300,0x5000f0005000f0,0x2222222222222222,0xaaaa0000ffff0000,0xffffffff50505050,0xfffff0f0fffff0f0,0xcccccccc00000000,0x3070307030703070,0xea00c000ea00c0,0x4400cc004400cc,0xffffffffaaaa0000,0xb0b03030b0b03030,0xfff0fff0ffa0ffa0,0xfff0fff0fff0fff0,0x2a2a2a2a2a2a2a2a,0x4c004c004c004c,0x5510ff305510ff30,0xffffffff00cc00cc,0xeaeaeaea,0xffeeffeeffeeffee,0xf000f000f000f00,0xeeeeeeee,0xbbbb333300000000,0x5555555540404040,0x5010f0305010f030,0xbbbb0000bbbb0000,0xff000000ff0000,0xfff0fff0ffc0ffc0,0xaaea00c0aaea00c0,0xeeee4444eeee4444,0xaafa0050aafa0050,0x4444eeee4444eeee,0xffeaffeaffeaffea,0xffffffff00440044,0xffff5050ffff5050,0xcccc0000cccc,0xff10ff30ff10ff30,0xeaea4040eaea4040,0xf0f0f0f0f0a0f0a0,0xff00ff00c000c0,0xb0b0b0b0b0b0b0b0,0x3f3f3f3f00000000,0x5555ffff0000aaaa,0xaaeaaaeaaaeaaaea,0xa0e0a0e0a0e0a0e0,0xffe0ffe0ffe0ffe0,0xc0d0c0d0c0d0c0d0,0xffbaff30ffbaff30,0xf010f030f010f030,0x7070707070707070,0xaaee0044aaee0044,0xc0c0c0c0eaeaeaea,0xf0f0f0f040404040,0xbabababababababa,0x5f005f005f005f00,0xf0f0f0f050505050,0xffff3300ffff3300,0x5555ffff4444cccc,0x2aa02aa02aa02aa,0xf0f00000f0f00000,0x5555ffff5500ffaa,0xd0d0d0d0d0d0d0d0,0xffffffff004400cc,0xc0eac0eac0eac0ea,0xc0c0c0c0,0xf0f0f0f00000f0f0,0xafafafaf00000000,0xff00ff00aa00aa,0xfcfc0000fcfc,0xfc00fc00fc00fc,0xfcf0fcf0fcf0fcf0,0xbabababa,0xffe0ffc0ffe0ffc0,0x4040eaea4040eaea,0xffaaffaaff00ff00,0xff33ff33ff00ff00,0x5555ffff00000000,0xff55ff55ff00ff00,0xbbbbbbbbaaaaaaaa,0xaaee0000aaee0000,0xcf8acf8acf8acf8a,0xf0b0f0b0f0b0f0b0,0xee00cc00ee00cc,0x4040cccc4040cccc,0xeaeaeaeac0c0c0c0,0xf000f000c000c0,0xff88ff88ff88ff88,0xaaffaaffaaaaaaaa,0x5f5f5f005f5f5f00,0xffff5f00ffff5f00,0xecececececececec,0xeaaac080eaaac080,0x5000f0a05000f0a0,0xcc8ccc8ccc8ccc8c,0xaaff005500000000,0x5510551055105510,0xffffffffa0a0a0a0,0xc0ffc0ffc0c0c0c0,0xcccc0000cccc0000,0xcc44cc44cc44cc44,0x3333000033330000,0xff40ffc0ff40ffc0,0x4c4c4c4c4c4c4c4c,0xffffffffeaeaeaea,0xeaea0000eaea,0xaaaaaaaa80808080,0xf000f000f030f030,0xf0f0f0f0f000f000,0xffff4444ffff4444,0x1010101010101010,0x8c8c8c8c8c8c8c8c,0xff33ff3300000000,0x55005500000000,0xffeeffee,0x4000c0004000c0,0xa0eca0eca0eca0ec,0xff00ff00fff0fff0,0xeaeac0c0,0xff22ff22ff22ff22,0xffffffff30303030,0xd5d5d5d5c0c0c0c0,0x5555555555005500,0x3f3f00003f3f0000,0x50505050,0xff003300ff003300,0xbaba3030,0x3320332033203320,0xffa0ffa0,0xff40ff40ff40ff40,0xefefccccefefcccc,0xf0b0f030f0b0f030,0xffaaffaac080c080,0xffeeffccffeeffcc,0xf0f0f0f000500050,0xbfbf3f3f00000000,0xcc00ccaaeeaaee,0xffff0000aaaa,0xffffc0c0c0c0c0c0,0xff00ff00440044,0x50505050f0f0f0f0,0xa0a0a0a0f0f0f0f0,0xcc88cc88ffaaffaa,0xbabababa00000000,0xf0c0f0c0f0c0f0c0,0xc0c0c0c0f0f0f0f0,0xaa22aa22aa22aa22,0x22aa22aa22aa22aa,0xffb0ffb0ffa0ffa0,0xffecffecffecffec,0xffffffff00500050,0xc080c080c080c080,0xfffffffff0a0f0a0,0xffffffffeaeac0c0,0xaaeeaaee00cc00cc,0x55555555aaaaaaaa,0xaaffaaffaaeeaaee,0xffffffff88888888,0xeeee0000eeee0000,0xe000e000e000e0,0xffffffff22222222,0xff44ff44ff44ff44,0xeeeecccc,0xffaaffaacc88cc88,0xf0f0f0f030303030,0xf000f000f0a0f0a0,0xfafafafaaaaaaaaa,0x300030003000300,0xfffcfffcfffcfffc,0xffff0f00ffff0f00,0xc0d0c0d0c0c0c0c0,0xf0e0f0e0f0e0f0e0,0xaaef0000aaef0000,0x1010f0f01010f0f0,0xf020f020f020f020,0xffa0ffa000000000,0xffffffffffa0ffa0,0xaa20aa20aa20aa20,0x3f003f003f2a3f2a,0x6666666666666666,0xcc00cccccc00cccc,0xf000f000f0f0f0f0,0xff00ff00500050,0x8a8a8a8a8a8a8a8a,0xf0a0f0affaaffaa,0xaaaaaaaa88888888,0xffffff00ff00ff00,0xbaba0000baba0000,0xf000f000500050,0x80808080aaaaaaaa,0x30303030f0f0f0f0,0xaaaaaaaaeeeeeeee,0x88888888aaaaaaaa,0xf0f0f0f000c000c0,0xffffaaaaaaaaaaaa,0xaaaaaaaaffffaaaa,0xa0a0a0a0a0a0a0a,0xffff0300ffff0300,0xf0f0f000f0f0f00,0xff00f000ff00f0,0x15003f2a15003f2a,0xffffffff4444eeee,0xaaee004caaee004c,0x5500ffa05500ffa0,0x5f005f00000000,0xc0e0c0e0c0e0c0e0,0xff00ff004400cc,0xaaaa0000eeeecccc,0xffb0ff30ffb0ff30,0xff80ff80ff80ff80,0xf010f010f010f010,0xc0ffc0c0c0ffc0c0,0xd000d000d000d0,0xfafafafaeaeaeaea,0xbfbfbfbf00000000,0xdcdcdcdcdcdcdcdc,0xffaf0000ffaf0000,0xffbaffbaffbaffba,0x55005500440044,0x50f0f00050f0f0,0xcceecceecceeccee,0xf0f0f0f04040c0c0,0xffff5555aaaa0000,0xbfbfbfbfaaaaaaaa,0xff2aff2aff2aff2a,0xaaaaaaaaeaeaeaea,0xf0fcf0fc00cc00cc,0xeaeaeaea00000000,0xbaba0000baba,0x8080808080808080,0xffffffff00aa00aa,0xaaaaaaaafafafafa,0xfafafafafafafafa,0xf0f0fff0f0f0fff0,0xff00f000ff00f000,0x3333330033333300,0xffffaaaaffffaaaa,0xffffffff5000f0a0,0xfcecfcecfcecfcec,0xffffffff004000c0,0x6060606060606060,0xff10ff10ff10ff10,0xc0c0c0c0ffeaffea,0xeeaacc88eeaacc88,0x550055ffaaffaa,0xa0e000c0a0e000c0,0x5555ffff4040c0c0,0xc000c0aaeaaaea,0xb0b0b0b0a0a0a0a0,0xaaffaaffaaeaaaea,0x5f5f5f5f00000000,0xcc40cc40cc40cc40,0xc0c0f0f0c0c0f0f0,0x44444444cccccccc,0xcccccccc44444444,0x88888888cccccccc,0xffccffcc,0xcc00cc,0xff00ff00ffccffcc,0xcc00cc00cccccccc,0x5050505040404040,0xffbbffbb00000000,0xf0a0f0a0,0xff33ff00ff33ff00,0xffff0000ffaa0000,0xffaa0000ffff0000,0xffaaffaaffaa,0xcc40ccc0cc40ccc0,0xffffffffffc0ffc0,0xffffffff00c000c0,0xc000c000ea00ea,0xaaee0000aaee,0xf000f0f0f000f0f0,0xaa00aa00aaaaaaaa,0x55000000550000,0xff00ff00ffffff00,0xeeeeeeeeaaaaaaaa,0xf000f0,0x3330333033303330,0xa0fca0fca0fca0fc,0xfffc0000fffc,0xff00fffcff00fffc,0xfffffcfcfffffcfc,0xf0f00000f0f0,0xfff00000fff0,0xff000000ff000000,0xbfa03f20bfa03f20,0x3f303f303f203f20,0x4400cc804400cc80,0xffffffff4040eaea,0xaaaa0000bbbb0000,0xec00ec00ec00ec,0xbaba1010baba1010,0x5544ffcc5544ffcc,0xfabaf030fabaf030,0xf0f0f0f0f030f030,0x5544ffee5544ffee,0x3020302030203020,0xa0f00050a0f00050,0xfff0fff0ff30ff30,0xff00ff00ffa0ffa0,0xc040c040c040c040,0x44aaee0044aaee,0xaaaa0000eaeac0c0,0xbaba303000000000,0xfafaf0f0eaeac0c0,0xaaff00ffaaee00cc,0x3f3f3f3f3f003f00,0xfff0fff0ff40ff40,0xffff000044440000,0xffffffff4040cccc,0xff44ffccff44ffcc,0x4444cccc,0xffbbffbbffaaffaa,0xccddccddcccccccc,0xcc88cc88cccccccc,0xe000c000e000c0,0x5050f0f04040c0c0,0x5500ff004400cc,0x880088aaaaaaaa,0xea00ea00c000c0,0x3f3f3f3f2a2a2a2a,0x5010501050105010,0xff00ffaaffaaffaa,0xffaaffaaff00ffaa,0xc0c0c0c0ffffc0c0,0x5050505000000000,0x3030f0f03030f0f0,0xffccffccff00ff00,0xcccccccccc00cc00,0xf0f0f0f0f0f0,0xcfcfcfcf00000000,0xf0a0f000f0a0f000,0xff55ff00ff55ff00,0xaaaaaaaaaa00aa00,0x5500550055005500,0xfca0fca0fca0fca0,0xa3a0a3a0a3a0a3a0,0xffff5c5cffff5c5c,0xfffffc00fffffc00,0xffff00fcffff00fc,0xfcfcfc00fcfcfc00,0xfcfc00fcfcfc00fc,0xa8a8a8a8a8a8a8a8,0xccccfcfcccccfcfc,0xf0000000f00,0xa0a0f0f0a0a0f0f0,0x88008800880088,0xfff0fff0ff00ffa0,0xf0f0f0f05000f0a0,0x336c336c336c336c,0x5f005fffa0ffa0,0x1050307010503070,0xbf103f30bf103f30,0xff00ff004000c0,0xffb0ffb0ffb0ffb0,0xffffffff5500ffa0,0xffa0ffa0cc80cc80,0x5f005f004c004c,0xffb3ffb3ffa0ffa0,0xcc80cc80ffa0ffa0,0xccdfccdfcccccccc,0xcc80cc80cccccccc,0xaafa0050,0x5510ffba5510ffba,0xbbaa3322bbaa3322,0xfaeaf0c0faeaf0c0,0x4040c0c0,0xffbbff3300000000,0xaaeaaaea00c000c0,0xa0f0a0f0a0e0a0e0,0xf0f0f0f0e0e0e0e0,0xaaaa0000bfbf0000,0xaaea0000aaea0000,0xc0c0eaeaeaeaeaea,0xeaeaeaeac0c0eaea,0xf070f070f070f070,0xbfbf0000bfbf0000,0xeaeaeaea40404040,0x40404040f0f0f0f0,0xdc00dc00dc00dc,0xff8cff8cff8cff8c,0xff50ff50ff00ff00,0xffffffffcc88cc88,0xc4c0c4c0c4c0c4c,0xffee0000ffee0000,0xffea0000ffea0000,0xffbb0000ffbb0000,0xf5f0f5f00000000,0xffaaffaa0000ffaa,0xcccccccc4040c0c0,0xaaaa0000fafaf0f0,0xff8aff8aff8aff8a,0xffffffff55445544,0xff88ff88ffaaffaa,0xff3fff3fff00ff00,0xc000c000f000f0,0xd5d5c0c0d5d5c0c0,0xffc0ffc0ffeaffea,0x55dd55dd00cc00cc,0xaaeeaaee00000000,0xaaeeaaee,0xa020a020a020a020,0x5555555500440044,0xffff00cc00cc00cc,0x4055405540404040,0xff00c000c000c0,0xfff0fff0ff00fff0,0xaaaaaaaa00880088,0x50d050d050d050d0,0xa0a0a0a080808080,0x44444444,0xffccff00ffccff00,0xffffffffcccc0000,0xffffffff33330000,0x8c8c0c0c8c8c0c0c,0xffffffff5050f0f0,0x5050f0f0,0xcc88cc00cc88cc00,0xffffffffffaaff00,0xffaaff00,0xcccccccc88888888,0xc0c0c0c000000000,0x5544554455445544,0xc0c0c0ccccccccc,0xcccccccc0c0c0c0c,0xeeeeaaaaeeeeaaaa,0x2222aaaa2222aaaa,0x22222222aaaaaaaa,0xaaaaaaaa22222222,0xaaffaaaaaaffaaaa,0xaa00aaaaaa00aaaa,0xc0c0c0c0c0c0c0c,0xaa00aa00aa00aa00,0x5f5f5c5c5f5f5c5c,0x5c5c5c5c5c5c5c5c,0xfc000000fc,0xff00fc00ff00fc,0xaaa0aaa0aaa0aaa0,0xfffffff0fffffff0,0xaaaaaa00aaaaaa00,0xf000f000f000f000,0xccc0ccc0ccc0ccc0,0xcccccc00cccccc00,0xffff00c0ffff00c0,0xffff00aaffff00aa,0xff550000ff550000,0xffff00f0ffff00f0,0xff0f0000ff0f0000,0x3f203f203f203f20,0xffffffff15003f2a,0xaaba0030aaba0030,0xeeaacc80eeaacc80,0xf000f003f203f20,0x3f103f303f103f30,0xfaaaf0a0faaaf0a0,0x5500ff000000aa,0x10003000100030,0xeea0cc80eea0cc80,0xaaff005f00000000,0xefef4040efef4040,0x1010b0b01010b0b0,0xafff0050afff0050,0xffffffff5544ffcc,0xafafafaf008c008c,0xff73ff7350505050,0xff00ff000000aa,0xffeaffea,0x3f2a3f2a,0xffbaffba,0xffffffffc080c080,0xff20ff20ff20ff20,0xffffffff30203020,0x55555555ffaaffaa,0xf0b0f0b0f0a0f0a0,0xc0d5c0d5c0c0c0c0,0xfff0fff0ff40ffc0,0xafef0000afef0000,0xccaaeeaaeeaaee,0xaaeeaaee00ccaaee,0xeaeaeaeaeaea,0x70007000700070,0x4040e0e04040e0e0,0x4400ee004400ee,0x40404040eaeaeaea,0xf000f000400040,0xf000f000f0b0f0b0,0xffff444444444444,0xb3b3b3b3a0a0a0a0,0xffffffff10101010,0x3310331033103310,0xccdcccdcccdcccdc,0xffafffaf00000000,0xffafffafff00ff00,0xeaeaeeeeeaeaeeee,0x8c8c8c8ccccccccc,0xcccccccc40404040,0xaaaa0000fafa5050,0x40404040cccccccc,0x88880000cccccccc,0x7373737350505050,0x4040404050505050,0xff50ff50ff40ff40,0x50505050ffff5050,0xffffffff33223322,0x33223322ffaaffaa,0xffaaffaa33223322,0xff3fff00ff3fff00,0x55005500400040,0xc080c080ffaaffaa,0xffffffaaffaaffaa,0xffeeccccffeecccc,0x500050f0f0f0f0,0xf0a0f0a000000000,0xfffafffaffaaffaa,0xf0a0f0a0f0f0f0f0,0x3010301030103010,0xf0f0f0f000a000a0,0x33bb33bb00aa00aa,0xff55ff55cc44cc44,0x3310333033103330,0x3333333310103030,0x5040f0c05040f0c0,0xf0e0f0c0f0e0f0c0,0xc0d0c0f0c0d0c0f0,0xc4c0ccc0c4c0ccc,0x5555ffff5500ff00,0xffbbffbbaaaaaaaa,0xbb00bb00aa00aa,0x7070707050505050,0x50005000f000f0,0xffeaffeaffc0ffc0,0xa0e0a0e000c000c0,0xff3fff3fff2aff2a,0xc0ffc0ffc0eac0ea,0xf000f000a000a0,0x2a2a2a2a,0xc000c0a0e0a0e0,0xd500d500c000c0,0xea00ea00eaeaeaea,0xf030f03000000000,0xf030f030,0xffaaffaaff88ff88,0xff55ff55ff44ff44,0xffff5555ffff4444,0xeaeaeaeaeac0eac0,0xeac0eac0eaeaeaea,0xc000c000ff00c0,0x6a6a6a6a6a6a6a6a,0x1515151500000000,0xffffffff2a2a2a2a,0xffaaffaaff80ff80,0xf000f0000000f0,0xa0f0a0f0a0a0a0a0,0xc000c0f0f0f0f0,0xffa0ffa0ff80ff80,0xfa00fa00ea00ea,0xa0a0a0a2a2a2a2a,0xaa00aa00880088,0xaa00aa00aa22aa22,0xfafafafafaaafaaa,0xa000a000a000a0,0xffafff00ffafff00,0x50dc50dc50dc50dc,0xcccccccccccc,0xcfcf0000cfcf0000,0xcc88ffaacc88ffaa,0xffffffffffaa0000,0xaa00aa,0xff55ff5500000000,0x30ba30ba30ba30ba,0xdcdcfcfcdcdcfcfc,0x3322330033223300,0x8888cccc8888cccc,0xffffffff55550000,0xff33ff33aa22aa22,0xc0c0c0c040404040,0xbbbbaaaabbbbaaaa,0x8888aaaa8888aaaa,0xffffffff00ff0000,0xba00ba00ba00ba,0x30ff303030ff3030,0xff330000ff330000,0xa0a0a0aaaaaaaaa,0xaaaaaaaa0a0a0a0a,0xcc00ccffff00cc,0x3232323232323232,0x5454545454545454,0xf0c0f0c0f0c0f0c,0xf3f0f3f0f3f0f3f0,0xcfcccfcccfcccfcc,0xffff005cffff005c,0x5f5f5c005f5f5c00,0x5c005c005c005c,0xcc00fc00cc00fc00,0xcc00fc00cc00fc,0xfcccfcccfcccfccc,0xccfcccfcccfcccfc,0xa0aaa0aaa0aaa0aa,0xaaaaa0a0aaaaa0a0,0xff00fff0ff00fff0,0xccc0ccc0ccc0ccc,0xafaaafaaafaaafaa,0x20a020a020a020a,0xaaaa02aaaaaa02aa,0xaaaa22aaaaaa22aa,0xaaa02aa0aaa02aa,0xfc000000fc00,0x33cc33cc33cc33cc,0xcc000000cc00,0xf000fc00f000fc00,0xfff03330fff03330,0xaaaaaaa0aaaaaaa0,0x30f030f030f030f0,0xffcc0000ffcc,0xf0fcf0fcf0fcf0fc,0xccff0000ccff0000,0xf0f0fcfcf0f0fcfc,0xff00ffccff00ffcc,0xccccffccccccffcc,0x330000003300,0xffffccccffffcccc,0xc000c000c000c,0xfa00fa00fa00fa,0x3333222233332222,0xff00aa00ff00aa00,0xfefefefefefefefe,0xfcfc0000fcfc0000,0xffaaaaaaffaaaaaa,0xaaff00ffaaea00c0,0x4e004e004e004e,0xff40ffe0ff40ffe0,0x4e004c004e004c,0x44004c0044004c,0x88cc004c88cc004c,0xaaff005faaaa0000,0xbaba1010,0xffffffff5544ffee,0xffeeff44ffeeff44,0xbaaa3020baaa3020,0xffaac080c080c080,0x3060306030603060,0xc090c090c090c090,0x3c6c3c6c3c6c3c6c,0xf5f0f5ff0a0f0a0,0x5555ffff4040eaea,0xeaea4040,0xffff5555eaea4040,0x55555555eaeaeaea,0xffff4040eaea4040,0x15151515eaeaeaea,0xc0aaeaaaeaaaea,0xaaeaaaea00c0aaea,0x5a5a5a5a6a6a6a6a,0xaa55aa55aa66aa66,0xfff8fff8ff88ff88,0xfff0fff0ff80ff80,0x9090909090909090,0x66006600660066,0x6262626262626262,0xf8f8f8f8f888f888,0x4040eeee4040eeee,0x44eeee0044eeee,0xbbbb111100000000,0xaaeeaaee00440044,0x440044aaeeaaee,0xf0f4f0f400440044,0xafafafaf04040404,0xffaaffaa44004400,0xaaaa0000eeee4444,0xaaaa4444eeee,0xe0e04040e0e04040,0xee004400ee0044,0xf400f400440044,0x40f040f040404040,0xf0f0404040404040,0xff004400440044,0x44004400ff0044,0xa0ffa0ffa0eca0ec,0x9c9c9c9c9c9c9c9c,0xbfbf1010bfbf1010,0xff50ff50cc40cc40,0xffafffafcc8ccc8c,0x3373337300500050,0xafaf0000ffff5050,0x4545444445454444,0xafafafaf50505050,0xfafa5050aaaa0000,0xaaaaaaaa50505050,0xaaaa5050fafa,0xffafffafff8cff8c,0x73007300500050,0xff005000500050,0x50005000ff0050,0x5500ffaa,0xaaaa0000ffaaffaa,0xaaff0055aaaa0000,0xffff5555ffaa5500,0xffea0000ffea,0xffbfffbfffaaffaa,0xffeaffeac0c0c0c0,0x3f3f3f3f3f2a3f2a,0xffba0000ffba0000,0xffbaffba00000000,0x3075307530303030,0x3366336633663366,0xfcf8fcf8cc88cc88,0x44ffee0044ffee,0xffee0044ffee0044,0xf0a0f0a0c080c080,0xf5f0f5f0c4c0c4c,0xf0a0f0a3f2a3f2a,0x50005030703070,0xf0a0f0a0f0b0f0b0,0xc080c080f0a0f0a0,0x3070307000500050,0xf3b3f3b3f0a0f0a0,0xffa0ffa0ff00ff00,0xcfdfcfdfcccccccc,0xc080c080cccccccc,0xffffffff0044cccc,0xffbb333300000000,0x55ffff0000ffaa,0x3070307030303030,0xf0f0f0a0f0a0f0a0,0xf0f0005000500050,0xf050f050c040c040,0xc0c0c0c0c0eac0ea,0xff55ff55c040c040,0xf0faf0fac0eac0ea,0xffffffffe0e0c0c0,0xe0e0c0c0,0xd5d5ffffc0c0c0c0,0xeaeac0c0aaaa0000,0xc0c0eaea0000aaaa,0xd500c000d500c0,0x50105010f030f030,0x55555555c0c0c0c0,0xff00ff00ea00ea,0xf0fcf0fca0eca0ec,0xffc0ffc0ff40ff40,0xf030f03050105010,0xfff0fff0ffaaffaa,0xff00ff00ff2aff2a,0xffd5ffd5ffc0ffc0,0x55d555d500c000c0,0x50d050d000c000c0,0xffff0000eaea0000,0xff00ff00ffeaffea,0xeaea0000ffff0000,0xeaffeaffeaeaeaea,0xffffeaeaeaeaeaea,0xff2aff2a,0xffff000040400000,0xffff404040404040,0x5555555555405540,0xffffffc0ffc0ffc0,0xaaea0000aaea,0xaaeaaaea00000000,0xaaeaaaea,0x5555555500400040,0xffff00c000c000c0,0x8080aaaa0000aaaa,0xff55ff55ff40ff40,0xffff5555ffff4040,0xaaaa0000eaea0000,0xaaaa0000eaea,0xff80ff80ffaaffaa,0x4055404040554040,0xd5d5d5d5d5c0d5c0,0xbfbfbfbfbfaabfaa,0x5555404040404040,0xffff5510ffff5510,0x4400cccc4400cccc,0xffeeff00ffeeff00,0xa0e0a0eaaeeaaee,0xace0aceaaeeaaee,0xaaeeaaee0ace0ace,0xf0f000c000c000c0,0xd0005000d00050,0xf020f0a0f020f0a0,0xffe0ffe0ffa0ffa0,0xd000d000500050,0xf020f020f0a0f0a0,0x50005000700070,0xf0a0f0a0f080f080,0xffa0ffa0ffb0ffb0,0xf050f050f040f040,0xfafa0000eaea0000,0xafaf0000bfbf0000,0xaaff0000aaee0000,0xffaa0000ffbb0000,0xffa0ffa0ffe0ffe0,0xf050f050f010f010,0x50005000d000d0,0xf0a0f0a0f020f020,0x70007000500050,0xf080f080f0a0f0a0,0xf0005000500050,0x50005000f00050,0xe0a0e0e0e0a0e0e0,0xf000f0a0f0a0f0a0,0xf0a0f0a0f000f0a0,0xff70ff70ff70ff70,0xf0f0f0f080808080,0xff00ff00880088,0xf0f0f0f070707070,0xb8b8b8b8b8b8b8b8,0xf8f8f8f888888888,0x88ff88ff88888888,0xe0e00000e0e00000,0x1f1f00001f1f0000,0xee000000ee0000,0xff110000ff110000,0xee00eeeeee00eeee,0xffd0ffd0ffd0ffd0,0xb000b000b000b0,0xf0f0f0f0b0b0b0b0,0x7474747474747474,0xf4f4f4f444444444,0x44ff444444ff4444,0x44ff44ff44444444,0x44444444ffff4444,0xff00ff00a000a0,0x5f5f5f5f4c4c4c4c,0xa0ffa0ffa0a0a0a0,0xefef0000efef0000,0xffff0050ffff0050,0xafaf0000ffff0000,0xffff0000afaf0000,0xff00ff00ff50ff50,0x7373505073735050,0x4040505040405050,0xafafafaf8c8c8c8c,0x50ff505050ff5050,0x5000505050005050,0x50ff50ff50505050,0x5000500050505050,0xffff505050505050,0x505050505050,0x5050505000005050,0x3322ffaa3322ffaa,0xffbbffaaffbbffaa,0xf0a00000f0a00000,0xf5f00000f5f0000,0xffaaffaa0f0a0f0a,0x44cccc0044cccc,0x55ffff00000000,0xf0a0f0f0f0a0f0f0,0xffffffff00550000,0xffaaffaaffffffaa,0x30b030b030b030b0,0xf0f0f0f0f050f050,0x2a002a002a002a,0x8a008a008a008a,0xf0faf0fa00aa00aa,0xa0a00000f0f0f0f0,0xff55ffffff00ff00,0x7070303070703030,0xffa0fff0ffa0fff0,0xf050f000f050f000,0x7575303075753030,0x55dd00cc55dd00cc,0xff00ffffaa00aaaa,0xf000f000f050f050,0xfff0fff0ff50ff50,0xcc00cc00cc88cc88,0xcc00cc00440044,0xf0f0f0f0aaaaaaaa,0xff00ffaaaaaaaa,0xa000a000f000f0,0xffffffff80808080,0x1515000015150000,0xaa2aaa2aaa2aaa2a,0xeaeaaaaaeaeaaaaa,0x2a2aaaaa2a2aaaaa,0xffffffffc0c00000,0xbfbfaaaabfbfaaaa,0x8080aaaa8080aaaa,0xffffffff3f3f0000,0xeaeaeaeaaaaaaaaa,0x2a2a2a2aaaaaaaaa,0x3f3f0000ffff0000,0xffff0000c0c00000,0xaaaaaaaa2a2a2a2a,0x5070507050705070,0xa0b0a0b0a0b0a0b0,0xfaeafaeafaeafaea,0xfabafabafabafaba,0xaaaaaaaaaaeeaaee,0xcc00ccf0fcf0fc,0xd0d05050d0d05050,0xff22ffaaff22ffaa,0xbabafafababafafa,0xff30fff0ff30fff0,0x7070505070705050,0xff88ffaaff88ffaa,0xeaeafafaeaeafafa,0xffc0fff0ffc0fff0,0xc000f000c000f0,0x5511550055115500,0xf030f000f030f000,0xe0e0e0e0a0a0a0a0,0xee00ee00aa00aa,0xd0d0d0d050505050,0xff22ff22ffaaffaa,0x5050505070707070,0xa0a0a0a0b0b0b0b0,0xf0f00000c0c00000,0xf0f00003f3f0000,0xff00ffffcc00cccc,0xff000000cc0000,0xff000000ff330000,0xa0a0a0a0e0e0e0e0,0xaa00aa00ee00ee,0x50505050d0d0d0d0,0xffaaffaaff22ff22,0xfafafafababababa,0xbbbb0000aaaa0000,0xbbbb0000aaaa,0xaaaaaaaaaafaaafa,0xf000f000f0,0xfa00fa00aa00aa,0xfafa0000aaaa0000,0xfafa0000aaaa,0xff0aff0affaaffaa,0xaa00aa00fa00fa,0xffaaffaaff0aff0a,0x5500550055505550,0x50f0505050f05050,0xeeaaeeeeeeaaeeee,0x30f0303030f03030,0xfaaafafafaaafafa,0x5050505050f050f0,0xa0a0a0a0a0f0a0f0,0xaaff0000aaaa0000,0xaaff0000aaaa,0x50f050f050505050,0xf0f0505050505050,0x50505050f0f05050,0xfafafafaaaaafafa,0x5500550055555500,0xf000f000f0f0f000,0x88888888,0x7777777700000000,0xa0a0a0a0,0x5050000050500000,0xc0c00000c0c00000,0xaa88aa88aa88aa88,0xcccccccc0000cccc]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x3e3e3e3e3e3e3e3e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32]
def s1_QM:List Nat:=[1,64,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x7f607f607f607f6
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xf000f000f000f,3,[0,1],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0x1111111111111111,3,[2,3],false):=mkSlice (w:=0) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,4,[3,0,1],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_4:SliceProp true s3_R s3_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_5:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[3,0,2],true):=mkSlice (w:=2) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_6:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[3,1,2],true):=mkSlice (w:=1) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xf000f000f000f,3,[0,1],false),(0x1111111111111111,3,[2,3],false),(0xf0f0f0f0f0f0f0f,4,[3,0,1],false),(0x3333333333333333,4,[0,2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xcccccccccccccccc,3,[3,0,2],true),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
 · exact s3_s_4
 · exact s3_s_5
 · exact s3_s_6
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,4,5,6,7,8,9,10],[0,3,11,12,13,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,16,32,64,0x80,0x100,0x200,0x400]
def s3_QM:List Nat:=[1,8,0x800,0x1000,0x2000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 7 7 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_4:=s3s 2 [0x3854b2d2855492e]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 7 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:2=s3_d_4.length:=rfl
def s3_d_5:=s3s 8 [0x41f23d1e2851e2851f,0xd83e82a3ae075c0f8]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=2) (nx:=s3_x_4) (s3h 4 7 [0x4b43]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC16 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:8=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=8) (nx:=s3_x_5) (s3h 4 7 [0]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0x6e6e6e6e6e6e6e6e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32,64]
def s4_QM:List Nat:=[1,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 0x1249 0x7fff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x1bfc1bfc1bfc1bfc
def s5_R:List Nat:=[0,1,2,3]
def s5_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x505050505050505,3,[1,3],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_1:SliceProp true s5_R s5_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s5_B s0_B s0_L (by decide+kernel)
theorem s5_s_2:SliceProp true s5_R s5_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s5_B s2_B s2_L (by decide+kernel)
theorem s5_s_3:SliceProp true s5_R s5_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_4:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s5_B s1_B s1_L (by decide+kernel)
theorem s5_s_5:SliceProp true s5_R s5_T (0x3333333333333333,4,[2,3,0],false):=mkSlice (w:=0) s5_B s4_B s4_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x505050505050505,3,[1,3],false),(0x2222222222222222,3,[2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true),(0x5555555555555555,4,[2,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3333333333333333,4,[2,3,0],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s5_s_0
 · exact s5_s_1
 · exact s5_s_2
 · exact s5_s_3
 · exact s5_s_4
 · exact s5_s_5
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x1000]
def s5_QM:List Nat:=[1,2,0x400,0x2000,0x4000,0x8000]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 6 6 63 10 6 64 0x41041041041041 0xfffffffffffffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (11,3)) else (65541,2)) else (65544,1))
def s5s:=Packed.states g_in4 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_4:=s5s 10 [0x2d3530df2e4170b72e,0x7c26c7dc06f95b80b7,0xb847d53c7d5347c80c,0x15447c]
set_option maxHeartbeats 0 in
theorem s5_l_4:LevelN true s5_T 4 s5_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 6 [0]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide+kernel)
def s5_x_4:=toC16 s5_d_4
set_option maxHeartbeats 0 in
theorem s5_n_4:10=s5_d_4.length:=rfl
def s5_d_5:=s5s 7 [0xf60fb81f3531e4171e,0x37c7c3447c2dc7]
set_option maxHeartbeats 0 in
theorem s5_l_5:LevelN true s5_T 5 s5_d_5:=levelStep_fast (nl:=10) (nx:=s5_x_4) (s5h 11 6 [0x330b2aeb0]) s5_cfg s5_l_4 s5_n_4 rfl (by decide+kernel)
def s5_x_5:=toC16 s5_d_5
set_option maxHeartbeats 0 in
theorem s5_n_5:7=s5_d_5.length:=rfl
def s5_d_6:=s5s 1 [15]
set_option maxHeartbeats 0 in
theorem s5_l_6:LevelN true s5_T 6 s5_d_6:=levelStep_fast (nl:=7) (nx:=s5_x_5) (s5h 4 6 [56]) s5_cfg s5_l_5 s5_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T:Nat:=0xbcbcbcbcbcbcbcbc
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s6_s_0
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,16,32,0x80]
def s6_QM:List Nat:=[1,2,64]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 0x1249 0x7fff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in3 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_3:=s6s 1 [7]
set_option maxHeartbeats 0 in
theorem s6_l_3:LevelN true s6_T 3 s6_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0x1e1e1e1e1e1e1e1e
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,4,8,16]
def s7_QM:List Nat:=[1,32,64,0x80]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x8bfc8bfc8bfc8bfc
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s8_B s0_B s0_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s8_B s6_B s6_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s8_QM:List Nat:=[1,2,0x400,0x1000,0x2000,0x4000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x2e2e2e2e2e2e2e2e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,32]
def s9_QM:List Nat:=[1,16,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 0 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T:Nat:=0xacfcacfcacfcacfc
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s10_B s9_B s9_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s10_QM:List Nat:=[1,2,0x100,0x200,0x1000,0x4000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0xacccacccacccaccc
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f0,3,[0,1,3],false):=mkSlice (w:=4) s11_B s2_B s2_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,64,0x80,0x400,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,32,0x100,0x200,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x35fa3fc035fa3fc
def s12_R:List Nat:=[0,1,2,3,4]
def s12_E:List (Nat×Nat×Nat):=[(0,12,13),(1,0,2),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xa0a00000a0a,3,[1,3],false):=mkSlice (w:=1) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x3030303030303030,3,[4,3,0],true):=mkSlice (w:=4) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0x33003300330033,4,[2,4,0],false):=mkSlice (w:=0) s12_B s4_B s4_L (by decide+kernel)
theorem s12_s_4:SliceProp true s12_R s12_T (0x505050505050505,4,[4,1,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_5:SliceProp true s12_R s12_T (0x50500000505,3,[1,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_6:SliceProp true s12_R s12_T (0x1111111111111111,4,[4,2,3],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
theorem s12_s_7:SliceProp true s12_R s12_T (0xaaaaaaaaaaaaaaaa,7,[1,3,2,4],false):=mkSlice (w:=1) s12_B s3_B s3_L (by decide+kernel)
theorem s12_s_8:SliceProp true s12_R s12_T (0x111100001111,3,[2,3],false):=mkSlice (w:=0) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_9:SliceProp true s12_R s12_T (0x3333333333333333,7,[0,3,4,2],false):=mkSlice (w:=0) s12_B s5_B s5_L (by decide+kernel)
theorem s12_s_10:SliceProp true s12_R s12_T (0xffff0000ffff,6,[0,2,1,3],false):=mkSlice (w:=0) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_11:SliceProp true s12_R s12_T (0x8888888888888888,3,[4,3,2],true):=mkSlice (w:=3) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_12:SliceProp true s12_R s12_T (0xff000000ff00,3,[1,2,0],true):=mkSlice (w:=8) s12_B s9_B s9_L (by decide+kernel)
theorem s12_s_13:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[4,1,2,0],true):=mkSlice (w:=8) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_14:SliceProp true s12_R s12_T (0x555500005555,4,[1,2,3],false):=mkSlice (w:=0) s12_B s7_B s7_L (by decide+kernel)
theorem s12_s_15:SliceProp true s12_R s12_T (0xc0c0c0c0c0c0c0c0,3,[4,3,0],true):=mkSlice (w:=6) s12_B s2_B s2_L (by decide+kernel)
theorem s12_s_16:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[4,3,0,2],true):=mkSlice (w:=2) s12_B s11_B s11_L (by decide+kernel)
theorem s12_s_17:SliceProp true s12_R s12_T (0x333300003333,4,[0,2,3],false):=mkSlice (w:=0) s12_B s6_B s6_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xa0a00000a0a,3,[1,3],false),(0x22002200220022,3,[2,4],false),(0x3030303030303030,3,[4,3,0],true),(0x33003300330033,4,[2,4,0],false),(0x505050505050505,4,[4,1,3],false),(0x50500000505,3,[1,3],false),(0x1111111111111111,4,[4,2,3],false),(0xaaaaaaaaaaaaaaaa,7,[1,3,2,4],false),(0x111100001111,3,[2,3],false),(0x3333333333333333,7,[0,3,4,2],false),(0xffff0000ffff,6,[0,2,1,3],false),(0x8888888888888888,3,[4,3,2],true),(0xff000000ff00,3,[1,2,0],true),(0xff00ff00ff00ff00,4,[4,1,2,0],true),(0x555500005555,4,[1,2,3],false),(0xc0c0c0c0c0c0c0c0,3,[4,3,0],true),(0xcccccccccccccccc,4,[4,3,0,2],true),(0x333300003333,4,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
 · exact s12_s_4
 · exact s12_s_5
 · exact s12_s_6
 · exact s12_s_7
 · exact s12_s_8
 · exact s12_s_9
 · exact s12_s_10
 · exact s12_s_11
 · exact s12_s_12
 · exact s12_s_13
 · exact s12_s_14
 · exact s12_s_15
 · exact s12_s_16
 · exact s12_s_17
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,1,2)]),(8,[]),(7,[(1,1,3)]),(9,[(0,0,3)]),(10,[]),(7,[]),(9,[(3,1,3)]),(9,[(1,1,2)]),(9,[(1,1,3)]),(7,[(1,0,2)]),(11,[]),(9,[]),(9,[(3,2,3)]),(9,[(1,2,3)]),(12,[]),(13,[]),(7,[(1,0,2),(2,4,1)]),(14,[]),(15,[]),(16,[]),(17,[]),(9,[(3,0,3)]),(9,[(3,2,3),(3,0,3)]),(7,[(2,0,2)])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,6,7,8,9,13,15,16,17,18,19,20,22,24,25],[0,1,10,11,12,14,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,64,0x80,0x100,0x200,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x1000000,0x2000000]
def s12_QM:List Nat:=[1,2,0x400,0x800,0x1000,0x4000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 31 31 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (39,7)) else (49,6)) else (bif bt v 5 then (44,6) else (38,6))) else (bif bt v 4 then (bif bt v 5 then (34,6) else (33,6)) else (bif bt v 5 then (31,6) else (23,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (22,6) else (8,6)) else (bif bt v 5 then (7,6) else (3,6))) else (bif bt v 4 then (65536,5) else (32,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (4,5)) else (5,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65542,2)))
def s12s:=Packed.states g_in5 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_2:=s12s 1 [0x1362ce27e60]
set_option maxHeartbeats 0 in
theorem s12_l_2:LevelN true s12_T 2 s12_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 31 [0]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide+kernel)
def s12_x_2:=toC16 s12_d_2
set_option maxHeartbeats 0 in
theorem s12_n_2:1=s12_d_2.length:=rfl
def s12_d_3:=s12s 19 [0xa382e3380b4947060,0x51c1ab9c0814d54d1c,0x64a383011f94706900,0x2ce6855328e0d200d,0x400b4b834282801697,0x1719a400b4b8167123,0xa960d65c20c9a05a5c,0xcd1c026cd1729c1c2a,0x22c26cd09fa00b9c26,0xb38a09c1c04d8b39c0,0x1c0b389f9a1c0]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=1) (nx:=s12_x_2) (s12h 2 31 [0x3fa]) s12_cfg s12_l_2 s12_n_2 rfl (by decide+kernel)
def s12_x_3:=toC16 s12_d_3
set_option maxHeartbeats 0 in
theorem s12_n_3:19=s12_d_3.length:=rfl
abbrev s12L4:=LevelN true s12_T 4
theorem s12g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 3 31 31 19 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_3 Wp hs=true):s12L4 Wp:=levelStep_fast (nl:=19) (nx:=s12_x_3) hs s12_cfg s12_l_3 s12_n_3 rfl h
def s12d4_0:=s12s 40 [0x481470246701692846,0x29470692051c04d9a,0x6880d2051c1a141481,0x20d9c1c1aa9a3c1470,0x574814706aa692051c,0xd1a05a459c9c51c1a5,0x4690705c668f02d2e0,0x1a12314148102b8342,0x123400b48b3891999c,0xe0b8cd091a405a5c1a,0x1acb834682077068d0,0x81426cd1c0d6dc1a3c,0xcd09f9e0ba426cd1e0,0x94f0116e026cd24026,0x1d3c1aeb834787068b,0x20116e0d0a0a41c1a4,0x835734787068504285,0xa08fdc1a3c383572c3,0x6880c4fcf047ee0d1,0x478706907cf0e1064b,0x22dc1a13f44173b83,0x22dc0b39e]
set_option maxHeartbeats 0 in
theorem s12l4_0:s12L4 s12d4_0:=s12g4 (s12h 37 31 [0xe347ce46badd723539,0xaf1c4ae570618e53a7,0x3c8f36ddbee]) (by decide+kernel)
def s12d4_1:=s12s 6 [0x3c3835f3478702ce58,0xb2a84d972955c1b09a,0x11613627e652e709]
set_option maxHeartbeats 0 in
theorem s12l4_1:s12L4 s12d4_1:=s12g4 (s12h 7 38 [0xb677be0184c02f9a,0x5d3]) (by decide+kernel)
def s12_d_4:=(s12d4_0 ++ s12d4_1)
theorem s12_l_4:s12L4 s12_d_4:=(LevelN_append s12l4_0 s12l4_1)
def s12_x_4:=toC16 s12_d_4
set_option maxHeartbeats 0 in
theorem s12_n_4:46=s12_d_4.length:=by decide+kernel
abbrev s12L5:=LevelN true s12_T 5
theorem s12g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s12_T 4 31 31 46 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s12_PM s12_QM s12_C16 s12_K16 s12_t.perms s12_x_4 Wp hs=true):s12L5 Wp:=levelStep_fast (nl:=46) (nx:=s12_x_4) hs s12_cfg s12_l_4 s12_n_4 rfl h
def s12d5_0:=s12s 40 [0xd1c0a3834782824656,0x3424678169344e28e0,0xa123380b49a1233338,0x6837cf01a2e0d1e1c1,0x1a1413e3809b347c70,0x13668f0e0d20d9e1c,0xc1a1413c102b834787,0x2e97068f0e0d1019e1,0x22dc1a3c383427e78,0xcbc40e689ce0d0509e,0x9b3633e0b38f822c59,0x3b826b83631413e380,0xd20509b2a9adb82e90,0x9d426c4fcba5d21365,0xc175c17297422dc04d,0xdc0a09d5c20e974d75,0xfdc175c0a08509d422,0xe90189f9748fdc1348,0x3841f2]
set_option maxHeartbeats 0 in
theorem s12l5_0:s12L5 s12d5_0:=s12g5 (s12h 87 31 [0x7231c8ce996e864919,0xfba2475f71e472bc66,0xb89c093b8b87721cf5,0xd916cc4044f764e563,0x6961f1cb36803cfee5,0xc2c500c54454454454,0x13af66dc4022123a4]) (by decide+kernel)
def s12d5_1:=s12s 9 [0x908b7027e6d2e7705d,0x5d704825908b704827,0xaab25d706c25d706be,0x209759acd9556cba6c,0x459]
set_option maxHeartbeats 0 in
theorem s12l5_1:s12L5 s12d5_1:=s12g5 (s12h 9 68 [0x1227d501326804b9a,0x1266d]) (by decide+kernel)
def s12_d_5:=(s12d5_0 ++ s12d5_1)
theorem s12_l_5:s12L5 s12_d_5:=(LevelN_append s12l5_0 s12l5_1)
def s12_x_5:=toC16 s12_d_5
set_option maxHeartbeats 0 in
theorem s12_n_5:49=s12_d_5.length:=by decide+kernel
def s12_d_6:=s12s 40 [0xa1a2b14345e16b345c,0xd170d091958d091978,0xe5e0d1345e7068b0e0,0x341425e08b345e341b,0xbe5d0d1705d706c65c,0xd205705d701365d701,0x9705d704065d702825,0x5d08b705d7027e5d2e,0x345084bcaba3d70142,0x7a5da3f4231fa108f8,0xe2f2071fab08f957c,0xf5651f9b28f558c7c4,0x8f822d094bc1165d64,0x7e4823f08b2412fa12,0xa1c]
set_option maxHeartbeats 0 in
theorem s12_l_6:LevelN true s12_T 6 s12_d_6:=levelStep_fast (nl:=49) (nx:=s12_x_5) (s12h 135 31 [0x72ea9d4e5b9d368a1d,0x495cf971f6cc5308f6,0xa09aac3cfb65faacf2,0x891cb6e203f4d69ea9,0x8985c23a1cf16dbd60,0x654296116220598d33,0x157d16bcb052e3e25d,0xd6ad7594d0af22d3b7,0x174a0646f7db3190ab,0xb8bd6b6a9a8ad0ed33,0xab97b0cd95]) s12_cfg s12_l_5 s12_n_5 rfl (by decide+kernel)
def s12_x_6:=toC16 s12_d_6
set_option maxHeartbeats 0 in
theorem s12_n_6:40=s12_d_6.length:=rfl
def s12_d_7:=s12s 10 [0x3447e84e3f703d343e,0x63f0c11f86f8fc80fc,0x508fc22c7e5d]
set_option maxHeartbeats 0 in
theorem s12_l_7:LevelN true s12_T 7 s12_d_7:=levelStep_fast (nl:=40) (nx:=s12_x_6) (s12h 62 31 [0x24cb8c8492498545d,0x82d4198d67a3112493,0x57bf641ad2e2b4b028,0xa17019115616d950c8,0x3a3b11bc59c05f6406,72]) s12_cfg s12_l_6 s12_n_6 rfl (by decide+kernel)
def s12_x_7:=toC16 s12_d_7
set_option maxHeartbeats 0 in
theorem s12_n_7:10=s12_d_7.length:=rfl
def s12_d_8:=s12s 1 [31]
set_option maxHeartbeats 0 in
theorem s12_l_8:LevelN true s12_T 8 s12_d_8:=levelStep_fast (nl:=10) (nx:=s12_x_7) (s12h 9 31 [0x126444ee448]) s12_cfg s12_l_7 s12_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 9 := lowSearch s12_B s12_l_8 (by decide +kernel)

def s13_T:Nat:=0x2c2c2c2c2c2c2c2c
def s13_R:List Nat:=[0,1,2]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s13_B s0_B s0_L (by decide+kernel)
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
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x2ac82ac82ac82ac8
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s14_B s0_B s0_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s14_B s13_B s13_L (by decide+kernel)
theorem s14_s_2:SliceProp true s14_R s14_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
 · exact s14_s_2
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[8,64,0x80,0x200,0x800,0x2000]
def s14_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0x8c14820d32a]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 3 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:=s14s 3 [0xc0f84e8f821b]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=2) (nx:=s14_x_3) (s14h 2 3 [6]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:3=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=3) (nx:=s14_x_4) (s14h 2 3 [2]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x2828282828282828
def s15_R:List Nat:=[0,1,2]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[8,32]
def s15_QM:List Nat:=[1,2,4,16,64,0x80]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 63 2 6 64 65 0xfff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in3 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_3:=s15s 1 [7]
set_option maxHeartbeats 0 in
theorem s15_l_3:LevelN true s15_T 3 s15_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T:Nat:=0xace0ace0ace0ace0
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s16_B s15_B s15_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s16_B s2_B s2_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s16_B s6_B s6_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[5,6,7,10,11,13,15],[0,1,2,3,4,8,9,12,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[32,64,0x80,0x400,0x800,0x2000,0x8000]
def s16_QM:List Nat:=[1,2,4,8,16,0x100,0x200,0x1000,0x4000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 2 [0x5691e5671d]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:2=s16_d_3.length:=rfl
def s16_d_4:=s16s 3 [0x6f8fa138f881e]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=2) (nx:=s16_x_3) (s16h 1 4 [1]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=3) (nx:=s16_x_4) (s16h 2 4 [1]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0xaca0aca0aca0aca
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s17_B s9_B s9_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s17_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0x2ce02ce02ce02ce
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,4,8,64,0x80,0x200]
def s18_QM:List Nat:=[1,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x2aacea002aacea0
def s19_R:List Nat:=[0,1,2,3,4]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0x333300003333,4,[0,2,3],false):=mkSlice (w:=0) s19_B s15_B s15_L (by decide+kernel)
theorem s19_s_1:SliceProp true s19_R s19_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_2:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s19_B s13_B s13_L (by decide+kernel)
theorem s19_s_3:SliceProp true s19_R s19_T (0x2222222222222222,4,[4,2,3],false):=mkSlice (w:=1) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_4:SliceProp true s19_R s19_T (0x222200002222,3,[2,3],false):=mkSlice (w:=1) s19_B s0_B s0_L (by decide+kernel)
theorem s19_s_5:SliceProp true s19_R s19_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_6:SliceProp true s19_R s19_T (0xf0f00000f0f0,3,[1,0,3],false):=mkSlice (w:=4) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_7:SliceProp true s19_R s19_T (0xc0c0c0c0c0c0c0c0,3,[0,3,4],false):=mkSlice (w:=6) s19_B s9_B s9_L (by decide+kernel)
theorem s19_s_8:SliceProp true s19_R s19_T (0xff00ff00ff00ff00,4,[0,1,2,4],false):=mkSlice (w:=8) s19_B s18_B s18_L (by decide+kernel)
theorem s19_s_9:SliceProp true s19_R s19_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s19_B s1_B s1_L (by decide+kernel)
theorem s19_s_10:SliceProp true s19_R s19_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s19_B s2_B s2_L (by decide+kernel)
theorem s19_s_11:SliceProp true s19_R s19_T (0xffff0000ffff,6,[1,0,3,2],false):=mkSlice (w:=0) s19_B s16_B s16_L (by decide+kernel)
theorem s19_s_12:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s19_B s14_B s14_L (by decide+kernel)
theorem s19_s_13:SliceProp true s19_R s19_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s19_B s17_B s17_L (by decide+kernel)
theorem s19_s_14:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false):=mkSlice (w:=1) s19_B s5_B s5_L (by decide+kernel)
def s19_Z:List SliceD:=[(0x333300003333,4,[0,2,3],false),(0x808080808080808,3,[3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x2222222222222222,4,[4,2,3],false),(0x222200002222,3,[2,3],false),(0xf000f000f000f00,3,[0,1,4],false),(0xf0f00000f0f0,3,[1,0,3],false),(0xc0c0c0c0c0c0c0c0,3,[0,3,4],false),(0xff00ff00ff00ff00,4,[0,1,2,4],false),(0x8888888888888888,4,[2,3,4],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xffff0000ffff,6,[1,0,3,2],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,4,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s19_s_0
 · exact s19_s_1
 · exact s19_s_2
 · exact s19_s_3
 · exact s19_s_4
 · exact s19_s_5
 · exact s19_s_6
 · exact s19_s_7
 · exact s19_s_8
 · exact s19_s_9
 · exact s19_s_10
 · exact s19_s_11
 · exact s19_s_12
 · exact s19_s_13
 · exact s19_s_14
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(3,0,2)]),(12,[(0,1,2)]),(11,[]),(12,[]),(13,[]),(14,[(0,0,3)]),(14,[(3,2,3)]),(12,[(2,1,3)]),(14,[(1,2,3)]),(14,[(1,1,3)]),(14,[(1,1,2)]),(14,[(3,1,3)]),(14,[]),(14,[(3,0,3)]),(11,[(0,2,3)]),(12,[(0,1,3)]),(14,[(3,0,3),(3,2,3)]),(14,[(0,0,3),(3,1,3)]),(11,[(3,2,3)]),(14,[(1,1,3),(2,4,2)]),(12,[(0,1,2),(3,4,0)]),(14,[(1,1,2),(0,4,3)]),(12,[(2,1,3),(0,1,2)]),(14,[(3,2,3),(1,4,1)]),(14,[(1,1,2),(3,4,3)]),(14,[(3,2,3),(1,1,2)]),(14,[(1,1,2),(3,1,3)])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[5,7,9,10,11,14,15,17,19,21,23,25],[0,1,2,3,4,6,8,12,13,16,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x100,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 38 38 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (39,7)) else (52,6)) else (bif bt v 5 then (41,6) else (40,6))) else (bif bt v 4 then (bif bt v 5 then (31,6) else (18,6)) else (bif bt v 5 then (14,6) else (4,6)))) else (bif bt v 3 then (bif bt v 4 then (15,5) else (12,5)) else (bif bt v 4 then (10,5) else (6,5)))) else (bif bt v 2 then (bif bt v 3 then (11,4) else (8,4)) else (bif bt v 3 then (7,4) else (5,4)))) else (bif bt v 1 then (bif bt v 2 then (65544,3) else (65542,3)) else (bif bt v 2 then (65541,3) else (65537,3))))
def s19s:=Packed.states g_in5 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 4 [0xac3f4d018235e13661,0x3104589587e9903044,0xc112b0a1]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 38 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
def s19_x_3:=toC16 s19_d_3
set_option maxHeartbeats 0 in
theorem s19_n_3:4=s19_d_3.length:=rfl
def s19_d_4:=s19s 22 [0x35e136550c11af7069,0x187e9a430426c3f4d2,0xb0fd3289587e971c12,0x4ace41a22565a08b09,0x13186089596834426c,0xb82862565a0c109b0a,0xb2b095ab59685f44ac,0x5b47c2561425608b12,0x8127143248938ed931,0x50c274d228613a2567,0x11f093ab785b9b08fc,87]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=4) (nx:=s19_x_3) (s19h 17 38 [0x9f787fbef2787f23f8,0x1b8f7]) s19_cfg s19_l_3 s19_n_3 rfl (by decide+kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxHeartbeats 0 in
theorem s19_n_4:22=s19_d_4.length:=rfl
abbrev s19L5:=LevelN true s19_T 5
theorem s19g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 4 38 38 22 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_4 Wp hs=true):s19L5 Wp:=levelStep_fast (nl:=22) (nx:=s19_x_4) hs s19_cfg s19_l_4 s19_n_4 rfl h
def s19d5_0:=s19s 40 [0x91af705d0d17013a79,0xa1361fa5d0c1701fa6,0xc34426cb6116e03f4d,0x6b0c109b2d86884d94,0x65e704865b0c170142,0xa184d96c4ac7c13625,0x2c26caeae63f35b1f8,0x25735d1f84d85095c2,0xaf8fc22c4fc9e28214,0x6cbc16e3b65c3611f9,0xb72c8ed86f9783447,0xf049c2749aaea3d143,0x1db0df3e06884e8ed9,0x7cf21a228613a7909d,0xa184d84e9e450c2743,0xa5da5d14309d2033c8,0x4e86f9e4274d9cba13,0xa5d0c109d0a1368608,0xa1c274ba51213]
set_option maxHeartbeats 0 in
theorem s19l5_0:s19L5 s19d5_0:=s19g5 (s19h 58 38 [0x8580920f187e240ccb,0x44df1c1bde1360f035,0x90d1f99a85024c91a,0x184a61015815efa106,97]) (by decide+kernel)
def s19d5_1:=s19s 25 [0x3c49c2849e11624e4f,0x8b0b70fd368938d79,0xdc284da11624e16e6d,0x368938d785b9b449c2,0xa16e5da5d1270b7577,0x4485b9743042dc284d,0xbc9e18235e4f5791f9,0x2070fd27abd8fc22c6,0x2ca2c3f4da4861fa4f,0x26b57d1f1708509742,0x4a1c284d61821be14,0xa13386094485099c3,0x11624e5166d0c1243]
set_option maxHeartbeats 0 in
theorem s19l5_1:s19L5 s19d5_1:=s19g5 (s19h 11 58 [0x2ccef2a82c8dd]) (by decide+kernel)
def s19_d_5:=(s19d5_0 ++ s19d5_1)
theorem s19_l_5:s19L5 s19_d_5:=(LevelN_append s19l5_0 s19l5_1)
def s19_x_5:=toC16 s19_d_5
set_option maxHeartbeats 0 in
theorem s19_n_5:65=s19_d_5.length:=by decide+kernel
abbrev s19L6:=LevelN true s19_T 6
theorem s19g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s19_T 5 38 38 65 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s19_PM s19_QM s19_C16 s19_K16 s19_t.perms s19_x_5 Wp hs=true):s19L6 Wp:=levelStep_fast (nl:=65) (nx:=s19_x_5) hs s19_cfg s19_l_5 s19_n_5 rfl h
def s19d6_0:=s19s 40 [0x705b701fa5d7013a5d,0x47e1363f0c1705b0d1,0x12f845b82f89f8fc50,0xc762863f1db1f380a,0xa84e85b977604e9745,0xcbe1a213a5f09d0b72,0x9d2e84e8ed97027437,0x55fcb228613a591430,0x9d0df2e86884e97427,0x422c274ba18213a5d0,0x11fec0a12f84e85097,0x9c7e16e60bab063f58,0xe5f0b70fd2e8938bc4,0x5b9742dc284be11616,0xa16e4d1270b7268938,0x5b86f9743442dcbab0,0]
set_option maxHeartbeats 0 in
theorem s19l6_0:s19L6 s19d6_0:=s19g6 (s19h 132 38 [0xd636f1f87290618558,0x27e01abf97658d1e0b,0x7b58c7166c0fc808a9,0xd9c136b690a2cdbd81,0x7164d60a068bcbdbac,0x91a2d4056b108e962,0x55201c754738b822c7,0x54a0de9b760ae9458b,0x5d0506925b4a04d383,0x910b]) (by decide+kernel)
def s19d6_1:=s19s 39 [0x7422c2dcba18216e5d,0xeb123f5871f85b8509,0xfd2f86887e97c6bc7,0x2c3f49e1821fa4f0df,0x25d4291e868a149742,0x6886f96cb847a1a25c,0xb47e8463f0d10a12f8,0x21be5b3671f9038fcb,0x6085093c37c284be18,0xcbe5123f0c12892f8,0x8b42b2e9218fc3049,0x4597422ca2cbe8563d,0x849e4823f28b1e8459,0x58d2fac585097c22c2,0x7ca1c7e50e1425f0a1,0x509b39]
set_option maxHeartbeats 0 in
theorem s19l6_1:s19L6 s19d6_1:=s19g6 (s19h 148 87 [0xd58b2f56e8cf5a0ed9,0xa837afeca1551231ea,0x411c1279c9031918d8,0x8518d56399c8d8d10e,0xa5c70d0e44d4246439,0x3e43054be49062b70c,0xc041daea24ba1bc461,0xc11e1990c26a9fa15,0x1372d4c4396b619515,0x9a5d08a8ef24216ca6,0x6d72e86723bd19e856,0xbec66a5cca98894e]) (by decide+kernel)
def s19_d_6:=(s19d6_0 ++ s19d6_1)
theorem s19_l_6:s19L6 s19_d_6:=(LevelN_append s19l6_0 s19l6_1)
def s19_x_6:=toC16 s19_d_6
set_option maxHeartbeats 0 in
theorem s19_n_6:79=s19_d_6.length:=by decide+kernel
def s19_d_7:=s19s 15 [0xe8f42747e82a3f703f,0xe3d0b71f981fec1f84,0xd11f87e8fd63c7e16,0x1f8458fc3047e1be3f,0xa1]
set_option maxHeartbeats 0 in
theorem s19_l_7:LevelN true s19_T 7 s19_d_7:=levelStep_fast (nl:=79) (nx:=s19_x_6) (s19h 140 38 [0x64c86cbb938c790db6,0xa9d6c1b3a4893ef02c,0x50da51f249c2c398ac,0xb6c7fb6ccd0dce13e5,0x6aea6e29c4894e7c35,0x83b92b5d414209de0f,0x328afa4a95a96b6e73,0xc8aa4ca7be72d3acc8,0x85daaab2c89b1866ca,0xe0da1622ada3290a54,0x1a599d13432faf209b,0x228ba48962689aa8cb,0xb082]) s19_cfg s19_l_6 s19_n_6 rfl (by decide+kernel)
def s19_x_7:=toC16 s19_d_7
set_option maxHeartbeats 0 in
theorem s19_n_7:15=s19_d_7.length:=rfl
def s19_d_8:=s19s 1 [31]
set_option maxHeartbeats 0 in
theorem s19_l_8:LevelN true s19_T 8 s19_d_8:=levelStep_fast (nl:=15) (nx:=s19_x_7) (s19h 11 38 [0xdb205b6d3f4]) s19_cfg s19_l_7 s19_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 9 := lowSearch s19_B s19_l_8 (by decide +kernel)

def s20_T:Nat:=0x6f606f606f606f6
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf000f000f000f00,3,[0,1],false):=mkSlice (w:=8) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccccccccccccccc,3,[3,0,2],true):=mkSlice (w:=2) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s20_B s9_B s9_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,3,[3,1,2],true):=mkSlice (w:=1) s20_B s2_B s2_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1],false),(0xcccccccccccccccc,3,[3,0,2],true),(0x5555555555555555,3,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,4,16,32,64,0x80,0x200,0x400]
def s20_QM:List Nat:=[1,8,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 4 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_5:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_5:LevelN true s20_T 5 s20_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0x6a6a6a6a6a6a6a6a
def s21_R:List Nat:=[0,1,2]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s21_B s0_B s0_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,32,64]
def s21_QM:List Nat:=[1,4,16,0x80]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 15 4 4 16 0x1111 0xffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in3 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [7]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0x3cec3cec3cec3cec
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s22_B s1_B s1_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s22_B s4_B s4_L (by decide+kernel)
theorem s22_s_3:SliceProp true s22_R s22_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
 · exact s22_s_3
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s22_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0xaac0aac0aac0aac0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s23_B s2_B s2_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[64,0x80,0x200,0x800,0x2000,0x8000]
def s23_QM:List Nat:=[1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0xbebebebebebebebe
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s24_B s0_B s0_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,4,8,16,32,0x80]
def s24_QM:List Nat:=[1,64]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 3 6 2 4 0x555 0xfff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in3 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [7]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0x6eff6a006eff6a
def s25_R:List Nat:=[0,1,2,3,4]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xcc000000cc,3,[0,2],false):=mkSlice (w:=2) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xf0000000f00000,3,[0,1],false):=mkSlice (w:=20) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0x404040404040404,3,[3,4],false):=mkSlice (w:=2) s25_B s0_B s0_L (by decide+kernel)
theorem s25_s_3:SliceProp true s25_R s25_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s25_B s13_B s13_L (by decide+kernel)
theorem s25_s_4:SliceProp true s25_R s25_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s25_B s4_B s4_L (by decide+kernel)
theorem s25_s_5:SliceProp true s25_R s25_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_6:SliceProp true s25_R s25_T (0xff00ff00ff00ff,6,[4,0,1,2],false):=mkSlice (w:=0) s25_B s22_B s22_L (by decide+kernel)
theorem s25_s_7:SliceProp true s25_R s25_T (0xff000000ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s21_B s21_L (by decide+kernel)
theorem s25_s_8:SliceProp true s25_R s25_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_9:SliceProp true s25_R s25_T (0xcccccccccccccccc,7,[0,2,3,4],false):=mkSlice (w:=2) s25_B s3_B s3_L (by decide+kernel)
theorem s25_s_10:SliceProp true s25_R s25_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s25_B s9_B s9_L (by decide+kernel)
theorem s25_s_11:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false):=mkSlice (w:=4) s25_B s20_B s20_L (by decide+kernel)
theorem s25_s_12:SliceProp true s25_R s25_T (0xa0a0a0a0a0a0a0a0,3,[4,1,3],true):=mkSlice (w:=5) s25_B s2_B s2_L (by decide+kernel)
theorem s25_s_13:SliceProp true s25_R s25_T (0x303030303030303,3,[0,3,4],false):=mkSlice (w:=0) s25_B s9_B s9_L (by decide+kernel)
theorem s25_s_14:SliceProp true s25_R s25_T (0xf0f00000f0f0,4,[3,0,1],false):=mkSlice (w:=4) s25_B s24_B s24_L (by decide+kernel)
theorem s25_s_15:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true):=mkSlice (w:=1) s25_B s23_B s23_L (by decide+kernel)
theorem s25_s_16:SliceProp true s25_R s25_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s25_B s9_B s9_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xcc000000cc,3,[0,2],false),(0xf0000000f00000,3,[0,1],false),(0x404040404040404,3,[3,4],false),(0x505050505050505,4,[1,3,4],false),(0xff000000ff0000,4,[0,1,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0xff000000ff,4,[0,1,2],false),(0x4444444444444444,4,[2,3,4],false),(0xcccccccccccccccc,7,[0,2,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[4,1,3],true),(0x303030303030303,3,[0,3,4],false),(0xf0f00000f0f0,4,[3,0,1],false),(0xaaaaaaaaaaaaaaaa,4,[4,1,2,3],true),(0x5050505050505050,3,[1,3,4],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
 · exact s25_s_3
 · exact s25_s_4
 · exact s25_s_5
 · exact s25_s_6
 · exact s25_s_7
 · exact s25_s_8
 · exact s25_s_9
 · exact s25_s_10
 · exact s25_s_11
 · exact s25_s_12
 · exact s25_s_13
 · exact s25_s_14
 · exact s25_s_15
 · exact s25_s_16
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[(1,0,2)]),(10,[]),(11,[]),(12,[]),(9,[]),(9,[(1,1,2)]),(9,[(1,0,3)]),(13,[]),(9,[(2,0,2)]),(14,[]),(9,[(2,1,2)]),(15,[]),(16,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,6,8,9,10,11,12,13,14,15,17,18,19,21,22],[0,2,4,7,16,20,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000]
def s25_QM:List Nat:=[1,4,16,0x80,0x10000,0x100000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 22 22 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65541,5) else (28,5)) else (bif bt v 4 then (23,5) else (22,5))) else (bif bt v 3 then (bif bt v 4 then (19,5) else (16,5)) else (bif bt v 4 then (7,5) else (1,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (14,4)) else (bif bt v 3 then (11,4) else (9,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (6,3)) else (65544,2)))
def s25s:=Packed.states g_in5 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0x216b43061]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 22 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
def s25_x_4:=toC16 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4:1=s25_d_4.length:=rfl
def s25_d_5:=s25s 4 [0xc6038e00832c84e856,0x42d3180d2d0]
set_option maxHeartbeats 0 in
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nl:=1) (nx:=s25_x_4) (s25h 2 22 [62]) s25_cfg s25_l_4 s25_n_4 rfl (by decide+kernel)
def s25_x_5:=toC16 s25_d_5
set_option maxHeartbeats 0 in
theorem s25_n_5:4=s25_d_5.length:=rfl
def s25_d_6:=s25s 23 [0xfcd182e84345e283f,0x450561060ba10417ba,0xd0bc5e12017821c2f0,0x18a827217a8272188b,0x1065d306d65d3691da,0xc8964c602c98c05d30,0x3204b43517a198bcc2,0x435204b43]
set_option maxHeartbeats 0 in
theorem s25_l_6:LevelN true s25_T 6 s25_d_6:=levelStep_fast (nl:=4) (nx:=s25_x_5) (s25h 13 22 [0x377cb9709d67cb]) s25_cfg s25_l_5 s25_n_5 rfl (by decide+kernel)
def s25_x_6:=toC16 s25_d_6
set_option maxHeartbeats 0 in
theorem s25_n_6:23=s25_d_6.length:=rfl
def s25_d_7:=s25s 18 [0x3f083e083f103f343f,0x7e51a3f003f503e50,0x80fc34476607b287e3,0x63f2eb1f8968fc80ec,0x3ac7e11]
set_option maxHeartbeats 0 in
theorem s25_l_7:LevelN true s25_T 7 s25_d_7:=levelStep_fast (nl:=23) (nx:=s25_x_6) (s25h 50 22 [0x2198d0cf21fdc67138,0x440927a344747a789e,0x9a27722a4d94ab7e43]) s25_cfg s25_l_6 s25_n_6 rfl (by decide+kernel)
def s25_x_7:=toC16 s25_d_7
set_option maxHeartbeats 0 in
theorem s25_n_7:18=s25_d_7.length:=rfl
def s25_d_8:=s25s 1 [31]
set_option maxHeartbeats 0 in
theorem s25_l_8:LevelN true s25_T 8 s25_d_8:=levelStep_fast (nl:=18) (nx:=s25_x_7) (s25h 13 22 [0x169d1f]) s25_cfg s25_l_7 s25_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T:Nat:=0x1a1a1a1a1a1a1a1a
def s26_R:List Nat:=[0,1,2]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s26_B s0_B s0_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,8,16]
def s26_QM:List Nat:=[1,4,32,64,0x80]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 31 3 5 32 0x421 0x7fff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in3 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [7]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x606060606060606
def s27_R:List Nat:=[0,1,2]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s27_B s0_B s0_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,4]
def s27_QM:List Nat:=[1,8,16,32,64,0x80]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 63 2 6 64 65 0xfff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in3 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [7]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:Nat:=0x25a025a025a025a
def s28_R:List Nat:=[0,1,2,3]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x33003300330033,3,[0,2],false):=mkSlice (w:=0) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s28_B s26_B s26_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s28_B s27_B s27_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x33003300330033,3,[0,2],false),(0x3333333333333333,4,[0,3,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,16,64,0x200]
def s28_QM:List Nat:=[1,4,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 3 3 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s28s:=Packed.states g_in4 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 3 [0x411e952c98b9417]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 3 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
def s28_x_3:=toC16 s28_d_3
set_option maxHeartbeats 0 in
theorem s28_n_3:3=s28_d_3.length:=rfl
def s28_d_4:=s28s 4 [0x40f91e8f9428f9a1f]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=3) (nx:=s28_x_3) (s28h 3 3 [26]) s28_cfg s28_l_3 s28_n_3 rfl (by decide+kernel)
def s28_x_4:=toC16 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:4=s28_d_4.length:=rfl
def s28_d_5:=s28s 1 [15]
set_option maxHeartbeats 0 in
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nl:=4) (nx:=s28_x_4) (s28h 2 3 [0]) s28_cfg s28_l_4 s28_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T:Nat:=0x8bf88bf88bf88bf8
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,3,[2,1,0],true):=mkSlice (w:=8) s29_B s9_B s9_L (by decide+kernel)
def s29_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def s29_QM:List Nat:=[1,2,4,0x400,0x1000,0x2000,0x4000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65537,1) else (65537,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 1 [0xdf1f]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 3 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide+kernel)
def s29_x_4:=toC16 s29_d_4
set_option maxHeartbeats 0 in
theorem s29_n_4:1=s29_d_4.length:=rfl
def s29_d_5:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=1) (nx:=s29_x_4) (s29h 1 3 [0]) s29_cfg s29_l_4 s29_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x25ace5a025ace5a
def s30_R:List Nat:=[0,1,2,3,4]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_1:SliceProp true s30_R s30_T (0xff000000ff0000,3,[0,2],false):=mkSlice (w:=16) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_2:SliceProp true s30_R s30_T (0xcc000000cc0000,3,[0,2],false):=mkSlice (w:=18) s30_B s0_B s0_L (by decide+kernel)
theorem s30_s_3:SliceProp true s30_R s30_T (0xaa00aa00aa00aa00,3,[4,2,1],true):=mkSlice (w:=9) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_4:SliceProp true s30_R s30_T (0x8888888888888888,3,[4,2,3],true):=mkSlice (w:=3) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_5:SliceProp true s30_R s30_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s30_B s20_B s20_L (by decide+kernel)
theorem s30_s_6:SliceProp true s30_R s30_T (0x4444444444444444,3,[2,3,4],false):=mkSlice (w:=2) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_7:SliceProp true s30_R s30_T (0xffff0000ffff,6,[1,3,0,2],false):=mkSlice (w:=0) s30_B s29_B s29_L (by decide+kernel)
theorem s30_s_8:SliceProp true s30_R s30_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s30_B s28_B s28_L (by decide+kernel)
theorem s30_s_9:SliceProp true s30_R s30_T (0xf0f00000f0f0,3,[0,3,1],true):=mkSlice (w:=4) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_10:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s30_B s9_B s9_L (by decide+kernel)
theorem s30_s_11:SliceProp true s30_R s30_T (0xc0c0c0c0c0c0c0c0,3,[4,0,3],true):=mkSlice (w:=6) s30_B s2_B s2_L (by decide+kernel)
theorem s30_s_12:SliceProp true s30_R s30_T (0xf0f0f0f0f0f0f0f0,4,[4,0,3,1],true):=mkSlice (w:=4) s30_B s10_B s10_L (by decide+kernel)
theorem s30_s_13:SliceProp true s30_R s30_T (0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true):=mkSlice (w:=1) s30_B s11_B s11_L (by decide+kernel)
theorem s30_s_14:SliceProp true s30_R s30_T (0x3333000033330000,4,[0,3,2],false):=mkSlice (w:=16) s30_B s26_B s26_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1,4],false),(0xff000000ff0000,3,[0,2],false),(0xcc000000cc0000,3,[0,2],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0x8888888888888888,3,[4,2,3],true),(0xcccccccccccccccc,6,[0,2,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0xffff0000ffff,6,[1,3,0,2],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f00000f0f0,3,[0,3,1],true),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xc0c0c0c0c0c0c0c0,3,[4,0,3],true),(0xf0f0f0f0f0f0f0f0,4,[4,0,3,1],true),(0xaaaaaaaaaaaaaaaa,4,[4,2,1,3],true),(0x3333000033330000,4,[0,3,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s30_s_0
 · exact s30_s_1
 · exact s30_s_2
 · exact s30_s_3
 · exact s30_s_4
 · exact s30_s_5
 · exact s30_s_6
 · exact s30_s_7
 · exact s30_s_8
 · exact s30_s_9
 · exact s30_s_10
 · exact s30_s_11
 · exact s30_s_12
 · exact s30_s_13
 · exact s30_s_14
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(8,[(2,0,2)])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4,6,9,10,11,14,15,17,19,20,22,25],[0,2,5,7,8,12,13,16,18,21,23,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16,64,0x200,0x400,0x800,0x4000,0x8000,0x20000,0x80000,0x100000,0x400000,0x2000000]
def s30_QM:List Nat:=[1,4,32,0x80,0x100,0x1000,0x2000,0x10000,0x40000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 16 16 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (12,5)) else (14,4)) else (bif bt v 3 then (11,4) else (9,4))) else (bif bt v 2 then (bif bt v 3 then (6,4) else (4,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (7,3)) else (65541,2)))
def s30s:=Packed.states g_in5 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_5:=s30s 4 [0x4aa13a47a5d1047a5a,0x13a40aa1027]
set_option maxHeartbeats 0 in
theorem s30_l_5:LevelN true s30_T 5 s30_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s30h 2 16 [0xaf]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide+kernel)
def s30_x_5:=toC16 s30_d_5
set_option maxHeartbeats 0 in
theorem s30_n_5:4=s30_d_5.length:=rfl
def s30_d_6:=s30s 9 [0x40fc8f47e50a3f343f,0xd11f84e8f540fc20fc,0x203f0]
set_option maxHeartbeats 0 in
theorem s30_l_6:LevelN true s30_T 6 s30_d_6:=levelStep_fast (nl:=4) (nx:=s30_x_5) (s30h 32 16 [0xe2f10fe20f47e9daad,0x9d3e0044e9f08948]) s30_cfg s30_l_5 s30_n_5 rfl (by decide+kernel)
def s30_x_6:=toC16 s30_d_6
set_option maxHeartbeats 0 in
theorem s30_n_6:9=s30_d_6.length:=rfl
def s30_d_7:=s30s 1 [31]
set_option maxHeartbeats 0 in
theorem s30_l_7:LevelN true s30_T 7 s30_d_7:=levelStep_fast (nl:=9) (nx:=s30_x_6) (s30h 8 16 [0x163a1268]) s30_cfg s30_l_6 s30_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 8 := lowSearch s30_B s30_l_7 (by decide +kernel)

def s31_T:Nat:=0x1aea1aea1aea1aea
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s31_B s15_B s15_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s31_B s7_B s7_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s26_B s26_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000]
def s31_QM:List Nat:=[1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_5:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 3 [0]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:Nat:=0x3ccfecc03ccfecc
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,8,12),(3,1,9),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0x1100110011001100,3,[2,4],false):=mkSlice (w:=8) s32_B s0_B s0_L (by decide+kernel)
theorem s32_s_1:SliceProp true s32_R s32_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s32_B s1_B s1_L (by decide+kernel)
theorem s32_s_2:SliceProp true s32_R s32_T (0xf000f000f000f00,4,[0,1,4],false):=mkSlice (w:=8) s32_B s1_B s1_L (by decide+kernel)
theorem s32_s_3:SliceProp true s32_R s32_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s32_B s26_B s26_L (by decide+kernel)
theorem s32_s_4:SliceProp true s32_R s32_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s32_B s0_B s0_L (by decide+kernel)
theorem s32_s_5:SliceProp true s32_R s32_T (0xa0a0a0a0a0a0a0a,4,[1,3,4],false):=mkSlice (w:=1) s32_B s4_B s4_L (by decide+kernel)
theorem s32_s_6:SliceProp true s32_R s32_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s32_B s22_B s22_L (by decide+kernel)
theorem s32_s_7:SliceProp true s32_R s32_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s32_B s31_B s31_L (by decide+kernel)
theorem s32_s_8:SliceProp true s32_R s32_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s32_B s9_B s9_L (by decide+kernel)
theorem s32_s_9:SliceProp true s32_R s32_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s32_B s26_B s26_L (by decide+kernel)
theorem s32_s_10:SliceProp true s32_R s32_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s32_B s21_B s21_L (by decide+kernel)
theorem s32_s_11:SliceProp true s32_R s32_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s32_B s9_B s9_L (by decide+kernel)
def s32_Z:List SliceD:=[(0x1100110011001100,3,[2,4],false),(0x3300330033003300,4,[0,2,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xa0a00000a0a0000,3,[1,3],false),(0xa0a0a0a0a0a0a0a,4,[1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0x505050505050505,4,[1,3,4],false),(0x5050505050505050,3,[1,3,4],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s32_s_0
 · exact s32_s_1
 · exact s32_s_2
 · exact s32_s_3
 · exact s32_s_4
 · exact s32_s_5
 · exact s32_s_6
 · exact s32_s_7
 · exact s32_s_8
 · exact s32_s_9
 · exact s32_s_10
 · exact s32_s_11
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,9,10,11,12,13,14,15,18,19,22,23,24,25],[0,1,4,5,8,16,17,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s32_QM:List Nat:=[1,2,16,32,0x100,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 12 12 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (8,4) else (3,4)) else (65544,3)) else (bif bt v 2 then (5,3) else (4,3))) else (bif bt v 1 then (65541,2) else (65537,2)))
def s32s:=Packed.states g_in5 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_5:=s32s 8 [0x437cb4b2a3e28d705a,0x5a5971f146977938a3,0xa5de4e70b365b59970,0xb3]
set_option maxHeartbeats 0 in
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s32h 14 12 [0x7cd233d3f6fd]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide+kernel)
def s32_x_5:=toC16 s32_d_5
set_option maxHeartbeats 0 in
theorem s32_n_5:8=s32_d_5.length:=rfl
def s32_d_6:=s32s 9 [0xc0eca347c6a63e883e,0x5e5de3f0df1d8bf8fd,0x508bcbbc]
set_option maxHeartbeats 0 in
theorem s32_l_6:LevelN true s32_T 6 s32_d_6:=levelStep_fast (nl:=8) (nx:=s32_x_5) (s32h 14 12 [0x7245e22c36e5]) s32_cfg s32_l_5 s32_n_5 rfl (by decide+kernel)
def s32_x_6:=toC16 s32_d_6
set_option maxHeartbeats 0 in
theorem s32_n_6:9=s32_d_6.length:=rfl
def s32_d_7:=s32s 1 [31]
set_option maxHeartbeats 0 in
theorem s32_l_7:LevelN true s32_T 7 s32_d_7:=levelStep_fast (nl:=9) (nx:=s32_x_6) (s32h 9 12 [0xdb8da58]) s32_cfg s32_l_6 s32_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def s33_T:Nat:=0x8bf8fcf88bf8fcf8
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s33_B s21_B s21_L (by decide+kernel)
theorem s33_s_1:SliceProp true s33_R s33_T (0x5555555555555555,6,[2,1,3,4],false):=mkSlice (w:=0) s33_B s31_B s31_L (by decide+kernel)
theorem s33_s_2:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false):=mkSlice (w:=0) s33_B s16_B s16_L (by decide+kernel)
theorem s33_s_3:SliceProp true s33_R s33_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s33_B s8_B s8_L (by decide+kernel)
theorem s33_s_4:SliceProp true s33_R s33_T (0xaa00aa00aa00aa00,4,[1,2,4],false):=mkSlice (w:=9) s33_B s24_B s24_L (by decide+kernel)
theorem s33_s_5:SliceProp true s33_R s33_T (0xaaaa0000aaaa0000,4,[1,2,3],false):=mkSlice (w:=17) s33_B s24_B s24_L (by decide+kernel)
theorem s33_s_6:SliceProp true s33_R s33_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s33_B s29_B s29_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x2222222222222222,4,[2,3,4],false),(0x5555555555555555,6,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,3,1,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xffff0000ffff0000,6,[0,1,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s33_s_0
 · exact s33_s_1
 · exact s33_s_2
 · exact s33_s_3
 · exact s33_s_4
 · exact s33_s_5
 · exact s33_s_6
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[3,4,5,6,7,10,11,12,13,14,15,19,20,21,22,23,24,25,27,31],[0,1,2,8,9,16,17,18,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def s33_QM:List Nat:=[1,2,4,0x100,0x200,0x10000,0x20000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 7 7 0xfff 20 12 0x1000 (ofL [0x1001001001001,0x1001001001001,0x1001001001001,0x1001001001001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65537,1))
def s33s:=Packed.states g_in5 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_6:=s33s 1 [0x543e]
set_option maxHeartbeats 0 in
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s33h 2 7 [0x65]) s33_cfg (LevelN_nil true s33_T 5) rfl rfl (by decide+kernel)
def s33_x_6:=toC16 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6:1=s33_d_6.length:=rfl
def s33_d_7:=s33s 1 [31]
set_option maxHeartbeats 0 in
theorem s33_l_7:LevelN true s33_T 7 s33_d_7:=levelStep_fast (nl:=1) (nx:=s33_x_6) (s33h 2 7 [6]) s33_cfg s33_l_6 s33_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T:Nat:=0xefe0efe0efe0efe
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s34_B s9_B s9_L (by decide+kernel)
def s34_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s34_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_3:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_3:LevelN true s34_T 3 s34_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T:Nat:=0x2e002e002e002e
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
def s35_Z:List SliceD:=[]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=fun _ h=>by cases h
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide)) (by decide+kernel)
def s35_PM:List Nat:=[2,4,8,32]
def s35_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_3:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_3:LevelN true s35_T 3 s35_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 0 [0]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 4 := lowSearch s35_B s35_l_3 (by decide +kernel)

def s36_T:Nat:=0xaefeaefeaefeaefe
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
def s36_Z:List SliceD:=[]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=fun _ h=>by cases h
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide)) (by decide+kernel)
def s36_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def s36_QM:List Nat:=[1,0x100,0x1000,0x4000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_3:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_3:LevelN true s36_T 3 s36_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 0 [0]) s36_cfg (LevelN_nil true s36_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 4 := lowSearch s36_B s36_l_3 (by decide +kernel)

def s37_T:Nat:=0x2eff2e002eff2e
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0x8888888888888888,3,[4,2,3],true):=mkSlice (w:=3) s37_B s2_B s2_L (by decide+kernel)
theorem s37_s_1:SliceProp true s37_R s37_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s37_B s9_B s9_L (by decide+kernel)
theorem s37_s_2:SliceProp true s37_R s37_T (0x5555555555555555,4,[1,3,2,4],false):=mkSlice (w:=0) s37_B s18_B s18_L (by decide+kernel)
theorem s37_s_3:SliceProp true s37_R s37_T (0xffff0000ffff0000,4,[0,1,2,3],false):=mkSlice (w:=16) s37_B s35_B s35_L (by decide+kernel)
theorem s37_s_4:SliceProp true s37_R s37_T (0xffff0000ffff,4,[3,0,1,2],false):=mkSlice (w:=0) s37_B s36_B s36_L (by decide+kernel)
theorem s37_s_5:SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s37_B s34_B s34_L (by decide+kernel)
def s37_Z:List SliceD:=[(0x8888888888888888,3,[4,2,3],true),(0x3030303030303030,3,[0,3,4],false),(0x5555555555555555,4,[1,3,2,4],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[3,0,1,2],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s37_s_0
 · exact s37_s_1
 · exact s37_s_2
 · exact s37_s_3
 · exact s37_s_4
 · exact s37_s_5
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,2,3,5,8,9,10,11,12,13,14,15,17,18,19,21],[0,4,6,7,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[2,4,8,32,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000]
def s37_QM:List Nat:=[1,16,64,0x80,0x10000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 6 6 0xffff 16 16 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65541,1))
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_5:=s37s 1 [31]
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s37h 3 6 [0x1040]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T:Nat:=0xefa0efa0efa0efa
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s38_B s1_B s1_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800]
def s38_QM:List Nat:=[1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_4:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_4:LevelN true s38_T 4 s38_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 1 [0]) s38_cfg (LevelN_nil true s38_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 5 := lowSearch s38_B s38_l_4 (by decide +kernel)

def s39_T:Nat:=0x3efe3efe3efe3efe
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s39_B s1_B s1_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s39_s_0
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s39_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_4:=s39s 1 [15]
set_option maxHeartbeats 0 in
theorem s39_l_4:LevelN true s39_T 4 s39_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 1 [0]) s39_cfg (LevelN_nil true s39_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 5 := lowSearch s39_B s39_l_4 (by decide +kernel)

def s40_T:Nat:=0x2aea2aea2aea2aea
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s40_B s9_B s9_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x2000]
def s40_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_3:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_3:LevelN true s40_T 3 s40_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 1 [0]) s40_cfg (LevelN_nil true s40_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 4 := lowSearch s40_B s40_l_3 (by decide +kernel)

def stop_T:Nat:=0x15503f70bfea3f60
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,0,8),(4,1,17),(5,4,36)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xf0,3,[0,1],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x4444444400000000,3,[2,3],false):=mkSlice (w:=34) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x50500000,3,[1,3],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x4444000000000000,3,[2,3],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x30000000300000,3,[0,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x50505050,3,[1,3],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xf0000000f0,4,[5,0,1],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0x808080808080808,3,[3,4,5],false):=mkSlice (w:=3) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xcccc00000000,4,[3,0,2],false):=mkSlice (w:=34) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa000a000a000a000,3,[5,1,4],true):=mkSlice (w:=13) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0x555500005555,6,[5,3,2,1],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x33003300330033,6,[2,0,4,5],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0x44440000,3,[2,3],false):=mkSlice (w:=18) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xcccccccc00000000,6,[3,4,2,0],false):=mkSlice (w:=34) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0x5050000050500000,4,[5,1,3],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0x5050505050505050,4,[5,1,3],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,6,[3,2,1,4,5],false):=mkSlice (w:=1) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x5555000000000000,4,[2,3,1],false):=mkSlice (w:=48) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x444400000000,3,[2,3],false):=mkSlice (w:=34) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0x5050,3,[1,3],false):=mkSlice (w:=4) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x5555555500000000,4,[2,3,1],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[4,1,5,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x202020202020202,3,[3,4,5],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xaaaa00000000,3,[3,2,1],false):=mkSlice (w:=33) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0x33000000330000,4,[2,0,5],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[4,0,3,1],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[2,3,0,5],false):=mkSlice (w:=18) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0x22002200220022,3,[2,4,5],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xcccccccc,6,[4,0,3,2],false):=mkSlice (w:=2) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0x3030000030300000,4,[3,0,5],false):=mkSlice (w:=20) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xf0f00000f0f00000,7,[1,3,0,5],false):=mkSlice (w:=20) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x505000005050,4,[5,1,3],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xcc000000cc000000,3,[5,2,0],true):=mkSlice (w:=26) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0x8800880088008800,3,[5,2,4],true):=mkSlice (w:=11) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x2222222222222222,4,[2,3,4,5],false):=mkSlice (w:=1) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xffff,6,[3,0,2,1],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0000000f0000000,3,[5,1,0],true):=mkSlice (w:=28) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff00ff,6,[4,2,0,1],false):=mkSlice (w:=0) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0x30003000300030,4,[0,5,4],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0x3333000033330000,5,[3,2,0,5],false):=mkSlice (w:=16) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0x55550000,4,[3,1,2],false):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xffff0000ffff,8,[5,3,0,2,1],false):=mkSlice (w:=0) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[3,4,2,0,5],false):=mkSlice (w:=2) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0x3030303030303030,5,[3,0,5,4],false):=mkSlice (w:=4) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xc0c00000c0c0000,3,[3,0,5],false):=mkSlice (w:=18) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x5555000055550000,6,[5,3,2,1],false):=mkSlice (w:=16) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xc0c0c0c0,3,[3,0,4],true):=mkSlice (w:=6) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xcccc,4,[3,0,2],false):=mkSlice (w:=2) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,4,[3,2,1,4],false):=mkSlice (w:=33) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xa000a000a000a0,3,[5,1,4],true):=mkSlice (w:=5) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xc0c00000c0c00000,3,[5,3,0],true):=mkSlice (w:=22) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xaaaa,3,[3,2,1],false):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false):=mkSlice (w:=2) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0x4444,3,[2,3],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0x8888888888888888,4,[3,4,2,5],false):=mkSlice (w:=3) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xffffffff,8,[4,0,3,2,1],false):=mkSlice (w:=0) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xcccc0000,4,[0,2,3],false):=mkSlice (w:=18) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[2,4,1,0,5],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xaaaaaaaa,4,[4,3,2,1],false):=mkSlice (w:=1) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xcc00cc,3,[4,2,0],false):=mkSlice (w:=2) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,9,[4,3,0,1,5],false):=mkSlice (w:=4) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[2,0,5],false):=mkSlice (w:=18) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0x555500000000,4,[2,3,1],false):=mkSlice (w:=32) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xff000000ff000000,4,[5,1,2,0],true):=mkSlice (w:=24) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c0,4,[5,3,0,4],true):=mkSlice (w:=6) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x444400004444,3,[2,3],false):=mkSlice (w:=2) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0x303000003030000,3,[3,0,5],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0x303030303030303,4,[3,0,4,5],false):=mkSlice (w:=0) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_68:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[3,2,1,0,5],false):=mkSlice (w:=16) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_69:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,4,[2,4,1,5],false):=mkSlice (w:=1) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_70:SliceProp true stop_R stop_T (0x5555,4,[3,1,2],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_71:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,4,[2,4,0,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xf0,3,[0,1],false),(0x4444444400000000,3,[2,3],false),(0x50500000,3,[1,3],false),(0x4444000000000000,3,[2,3],false),(0x30000000300000,3,[0,5],false),(0x50505050,3,[1,3],false),(0xf0000000f0,4,[5,0,1],false),(0x808080808080808,3,[3,4,5],false),(0xcccc00000000,4,[3,0,2],false),(0xa000a000a000a000,3,[5,1,4],true),(0x555500005555,6,[5,3,2,1],false),(0x33003300330033,6,[2,0,4,5],false),(0x44440000,3,[2,3],false),(0xcccccccc00000000,6,[3,4,2,0],false),(0x5050000050500000,4,[5,1,3],false),(0x5050505050505050,4,[5,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[3,2,1,4,5],false),(0x5555000000000000,4,[2,3,1],false),(0x444400000000,3,[2,3],false),(0x5050,3,[1,3],false),(0x5555555500000000,4,[2,3,1],false),(0xf000f000f000f0,7,[4,1,5,0],false),(0x202020202020202,3,[3,4,5],false),(0xaaaa00000000,3,[3,2,1],false),(0x33000000330000,4,[2,0,5],false),(0xf0f0f0f0,6,[4,0,3,1],false),(0xcccc0000cccc0000,6,[2,3,0,5],false),(0x22002200220022,3,[2,4,5],false),(0xcccccccc,6,[4,0,3,2],false),(0x3030000030300000,4,[3,0,5],false),(0xf0f00000f0f00000,7,[1,3,0,5],false),(0x505000005050,4,[5,1,3],false),(0xcc000000cc000000,3,[5,2,0],true),(0x8800880088008800,3,[5,2,4],true),(0x2222222222222222,4,[2,3,4,5],false),(0xffff,6,[3,0,2,1],false),(0xf0000000f0000000,3,[5,1,0],true),(0xff00ff,6,[4,2,0,1],false),(0x30003000300030,4,[0,5,4],false),(0x3333000033330000,5,[3,2,0,5],false),(0x55550000,4,[3,1,2],false),(0xffff0000ffff,8,[5,3,0,2,1],false),(0xcccccccccccccccc,8,[3,4,2,0,5],false),(0x3030303030303030,5,[3,0,5,4],false),(0xc0c00000c0c0000,3,[3,0,5],false),(0x5555000055550000,6,[5,3,2,1],false),(0xc0c0c0c0,3,[3,0,4],true),(0xcccc,4,[3,0,2],false),(0xaaaaaaaa00000000,4,[3,2,1,4],false),(0xa000a000a000a0,3,[5,1,4],true),(0xc0c00000c0c00000,3,[5,3,0],true),(0xaaaa,3,[3,2,1],false),(0xc0c0c0c0c0c0c0c,4,[3,0,4,5],false),(0x4444,3,[2,3],false),(0x8888888888888888,4,[3,4,2,5],false),(0xffffffff,8,[4,0,3,2,1],false),(0xcccc0000,4,[0,2,3],false),(0xff00ff00ff00ff,9,[2,4,1,0,5],false),(0xaaaaaaaa,4,[4,3,2,1],false),(0xcc00cc,3,[4,2,0],false),(0xf0f0f0f0f0f0f0f0,9,[4,3,0,1,5],false),(0xcc000000cc0000,3,[2,0,5],false),(0x555500000000,4,[2,3,1],false),(0xff000000ff000000,4,[5,1,2,0],true),(0xc0c0c0c0c0c0c0c0,4,[5,3,0,4],true),(0x444400004444,3,[2,3],false),(0x303000003030000,3,[3,0,5],false),(0x303030303030303,4,[3,0,4,5],false),(0xffff0000ffff0000,9,[3,2,1,0,5],false),(0xaa00aa00aa00aa,4,[2,4,1,5],false),(0x5555,4,[3,1,2],false),(0xcc00cc00cc00cc,4,[2,4,0,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
 · exact stop_s_66
 · exact stop_s_67
 · exact stop_s_68
 · exact stop_s_69
 · exact stop_s_70
 · exact stop_s_71
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(11,[(0,1,2)]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[(0,0,3)]),(22,[]),(23,[]),(21,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(21,[(3,2,3)]),(41,[(0,3,4)]),(21,[(1,1,3)]),(30,[(1,1,2)]),(42,[]),(30,[(1,0,2)]),(42,[(0,1,3)]),(42,[(1,0,3)]),(21,[(3,0,3)]),(43,[]),(11,[(2,1,3)]),(44,[]),(45,[]),(46,[]),(21,[(1,2,3)]),(21,[(3,1,3)]),(41,[]),(21,[(1,1,2)]),(47,[]),(48,[]),(49,[]),(50,[]),(51,[]),(11,[(0,1,3)]),(52,[]),(41,[(3,1,4)]),(42,[(1,0,3),(0,1,3)]),(53,[]),(54,[]),(42,[(2,2,3)]),(55,[]),(11,[(0,1,2),(3,4,0)]),(41,[(2,3,4)]),(56,[]),(57,[(0,1,3)]),(58,[]),(37,[(3,0,2)]),(42,[(3,0,2)]),(59,[]),(30,[(1,0,3)]),(60,[(0,0,2)]),(60,[(3,2,3)]),(61,[]),(13,[(3,0,2)]),(62,[]),(41,[(1,1,2)]),(63,[]),(60,[(0,0,2),(1,2,3)]),(60,[(3,2,3),(0,0,2)]),(60,[(0,0,2),(3,5,3)]),(64,[]),(65,[]),(60,[(3,2,3),(1,5,4)]),(41,[(3,2,3)]),(42,[(2,2,3),(0,1,3)]),(60,[(1,2,3)]),(60,[(0,0,2),(1,5,3)]),(60,[(2,3,4)]),(66,[]),(55,[(3,0,1)]),(60,[(2,2,4)]),(67,[]),(68,[(1,0,3)]),(60,[(1,2,4)]),(60,[(0,0,2),(1,3,4)]),(60,[(1,3,4)]),(21,[(0,0,3),(3,1,3)]),(57,[(2,3,4)]),(57,[(1,2,3),(0,1,3)]),(60,[(0,2,0),(3,5,3),(1,6,4)]),(60,[(2,3,4),(0,0,2)]),(57,[(1,3,4)]),(30,[(2,0,2)]),(60,[]),(60,[(1,2,1),(0,2,0),(2,3,5)]),(30,[(1,1,3)]),(60,[(0,2,3)]),(68,[(2,2,3)]),(41,[(0,3,4),(1,5,0)]),(57,[(0,1,3),(1,5,2)]),(60,[(3,2,3),(1,5,4),(0,2,0)]),(11,[(2,1,3),(0,1,2)]),(57,[(1,3,4),(0,1,3)]),(69,[]),(13,[(0,0,2)]),(68,[(1,3,4)]),(60,[(2,2,3)]),(41,[(0,3,4),(1,0,4)]),(57,[(0,1,3),(2,3,4)]),(60,[(1,3,4),(2,5,2)]),(68,[(2,1,3),(0,5,2)]),(60,[(0,0,2),(1,1,2)]),(57,[]),(28,[(3,2,3)]),(70,[]),(60,[(1,2,1),(0,2,0),(3,6,5)]),(57,[(3,1,3)]),(57,[(1,2,3)]),(57,[(0,1,3),(3,5,0)]),(41,[(1,0,4)]),(57,[(1,2,4),(0,1,3)]),(60,[(1,2,3),(0,5,0)]),(57,[(3,1,3),(0,1,3)]),(68,[(3,0,2),(1,5,3)]),(68,[]),(68,[(3,0,2)]),(42,[(1,2,3)]),(71,[]),(41,[(1,1,2),(1,5,0)]),(57,[(1,2,4)]),(60,[(1,1,2)]),(68,[(1,0,4)]),(57,[(3,2,3)]),(42,[(1,0,2)]),(13,[(1,0,2)]),(68,[(2,2,3),(1,5,4)]),(21,[(1,1,2),(0,4,3)]),(57,[(2,1,3)]),(42,[(2,0,3)]),(60,[(1,1,2),(0,5,3)]),(57,[(0,1,3),(3,2,3)]),(60,[(0,2,0),(1,5,3),(3,5,3)]),(68,[(1,0,3),(3,5,2)]),(68,[(2,2,4)]),(60,[(1,2,1),(0,2,0),(1,3,5)]),(60,[(1,1,2),(3,5,3)]),(41,[(1,1,2),(0,5,4)]),(57,[(2,1,4)]),(60,[(1,2,3),(1,5,4)]),(21,[(3,2,3),(3,0,3)]),(41,[(1,0,4),(0,5,3)]),(60,[(1,3,4),(2,2,4)]),(68,[(3,0,4)]),(42,[(0,0,2)]),(60,[(1,2,1),(0,2,0),(0,3,5)]),(68,[(0,2,4)]),(60,[(0,0,2),(1,5,1)]),(21,[(3,2,3),(1,4,1)]),(41,[(3,0,3)]),(60,[(2,2,4),(1,5,3)]),(60,[(1,2,3),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,6,3)]),(60,[(1,1,2),(3,2,3)]),(68,[(2,2,3),(3,5,4)]),(60,[(2,3,4),(1,5,2)]),(60,[(1,2,3),(1,1,2)]),(60,[(1,2,3),(1,2,1),(0,2,0)]),(21,[(1,1,3),(2,4,2)]),(41,[(1,0,4),(3,2,3)]),(60,[(1,2,1),(0,2,0),(3,6,3)]),(41,[(1,0,4),(2,5,1)]),(57,[(0,1,3),(3,5,2)]),(68,[(3,3,4)]),(60,[(3,2,3),(1,2,1),(0,2,0)]),(57,[(2,3,4),(3,1,3)]),(57,[(3,1,3),(1,3,4)]),(68,[(1,0,3),(0,5,2)]),(60,[(1,1,2),(2,5,4)]),(57,[(1,2,4),(2,5,3)]),(57,[(0,3,1),(3,5,3),(1,6,4)]),(60,[(1,1,2),(1,5,4)]),(41,[(1,1,2),(1,0,4)]),(60,[(1,1,2),(1,5,3)]),(60,[(1,1,2),(2,5,3)]),(60,[(1,2,1),(0,2,0),(3,3,5)]),(60,[(2,3,4),(1,1,2)]),(41,[(1,0,1)]),(60,[(1,2,1),(0,2,0),(1,5,4)]),(60,[(1,1,2),(1,3,4)]),(68,[(2,1,3)]),(37,[(3,2,3)]),(30,[(1,0,2),(2,4,1)]),(57,[(1,2,4),(0,5,3)]),(60,[(0,2,0),(3,5,3),(1,6,4),(1,5,3)]),(60,[(2,2,4),(1,5,1)]),(57,[(1,3,4),(0,5,1)]),(68,[(2,1,3),(0,5,0)]),(57,[(0,3,1),(3,5,0),(3,5,3)]),(60,[(0,2,0),(1,3,4),(3,5,6)]),(68,[(1,2,3)]),(57,[(1,2,3),(0,5,1)]),(60,[(3,2,3),(3,5,0)]),(60,[(1,2,1),(0,2,0),(1,3,4)]),(68,[(3,0,2),(2,1,3)]),(60,[(1,2,1),(0,2,0),(2,5,4)]),(57,[(2,1,2)]),(30,[(1,1,2),(2,4,0)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4)]),(57,[(3,1,3),(1,2,3)]),(68,[(2,1,3),(2,5,2)]),(68,[(2,1,3),(2,5,0)]),(68,[(3,3,1),(0,5,2),(1,6,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(0,7,5)]),(57,[(2,1,4),(3,5,3)]),(57,[(1,1,3)]),(60,[(1,2,4),(0,5,0)]),(60,[(1,2,1),(0,2,0),(3,6,3),(1,7,4)]),(57,[(1,3,4),(2,5,1)]),(57,[(1,2,3),(1,5,4)]),(60,[(1,2,1),(0,2,0),(2,3,4)]),(57,[(1,2,4),(3,1,3)]),(60,[(2,2,3),(1,5,1)]),(60,[(3,2,3),(1,5,4),(1,2,1)]),(60,[(1,2,1),(0,2,0),(2,3,5),(1,7,6)]),(68,[(2,0,3)]),(68,[(3,3,1),(0,5,2),(1,6,4)]),(57,[(1,1,4)]),(68,[(3,0,2),(1,0,3)]),(60,[(1,1,2),(0,5,0)]),(60,[(3,2,3),(1,5,4),(1,2,1),(0,2,0)]),(57,[(2,3,4),(1,5,2)]),(60,[(1,2,1),(0,2,0),(0,3,5),(1,3,5)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,6,3)]),(21,[(3,2,3),(1,1,2)]),(57,[(1,2,3),(2,5,1)]),(57,[(3,2,3),(3,1,3)]),(57,[(2,1,4),(1,3,4)]),(57,[(1,3,2),(0,3,1),(3,6,0)]),(57,[(1,2,3),(2,5,4)]),(68,[(1,3,0),(2,2,5),(1,6,3)]),(57,[(2,3,4),(1,3,4)]),(57,[(1,3,2),(0,3,1),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(2,7,5)]),(60,[(0,2,3),(1,5,1)]),(60,[(1,2,1),(0,2,0),(1,3,4),(0,5,7)]),(57,[(1,2,4),(2,3,4)]),(60,[(1,2,1),(1,3,4),(0,5,6)]),(60,[(1,2,1),(0,3,5),(1,3,5)]),(60,[(1,2,1),(2,3,5),(2,5,4)]),(60,[(1,2,1),(0,2,0),(1,3,5),(2,7,4)]),(57,[(2,1,4),(1,2,4)]),(60,[(1,2,1),(3,3,5),(2,6,4)]),(60,[(2,2,4),(1,5,1),(3,3,6)]),(60,[(1,2,1),(1,3,4),(3,2,6)]),(68,[(3,3,1),(0,5,2),(2,5,0)]),(60,[(1,2,1),(1,3,5),(2,6,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,6,5)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4),(3,6,8)]),(57,[(3,2,3),(1,5,4)]),(60,[(1,2,1),(2,3,5),(1,6,4)]),(60,[(1,2,1),(0,2,0),(2,3,5),(2,5,4)]),(60,[(1,2,1),(0,2,0),(2,3,5),(1,7,4)]),(60,[(1,2,1),(0,2,0),(1,5,4),(3,6,7)]),(42,[(2,0,2)]),(60,[(1,2,1),(0,3,5),(2,5,4)]),(60,[(1,2,1),(0,3,5),(1,3,5),(2,7,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(1,3,5)]),(68,[(0,0,2)]),(60,[(1,2,1),(0,2,0),(0,3,5),(2,5,4)]),(68,[(2,0,4)]),(57,[(3,1,3),(1,5,4)]),(57,[(2,1,4),(1,5,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,3,5)]),(60,[(1,2,1),(0,2,0),(0,3,5),(1,3,5),(2,8,4)]),(68,[(3,3,1),(0,5,2),(1,6,3),(1,6,4)]),(60,[(1,2,1),(3,3,5),(1,3,4)]),(60,[(1,2,1),(1,3,4),(2,5,4)]),(60,[(1,2,1),(2,5,4),(1,6,3)]),(57,[(1,3,2),(2,3,1),(2,5,4)]),(60,[(1,2,1),(0,2,0),(3,6,5),(1,7,4),(1,6,3)]),(60,[(1,2,1),(0,2,0),(2,5,4),(1,7,3)]),(68,[(1,0,3),(2,0,3)]),(57,[(1,2,4),(3,3,5),(2,1,4)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,7,5),(1,8,4)]),(57,[(1,2,4),(2,1,4),(3,6,3)]),(60,[(1,2,1),(0,2,0),(1,6,3),(3,7,5)]),(57,[(3,2,3),(2,5,4)]),(60,[(1,2,1),(0,2,0),(3,3,5),(2,7,4)]),(60,[(1,2,1),(0,2,0),(3,3,5),(1,3,4)]),(60,[(1,2,1),(0,2,0),(1,3,4),(2,5,4)]),(42,[(3,0,2),(2,0,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[5,6,8,9,10,11,12,13,17,19,21,22,23,24,25,26,27,28,29,31,36,37,38,40,41,42,43,44,45,52,54,56,58,60],[0,1,2,3,4,7,14,15,16,18,20,30,32,33,34,35,39,46,47,48,49,50,51,53,55,57,59,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[32,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x20000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,0x80,0x4000,0x8000,0x10000,0x40000,0x100000,0x40000000,0x100000000,0x200000000,0x400000000,0x800000000,0x8000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 314 314 0x3fffffff 34 30 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (bif bt v 10 then (146,11) else (143,11))) else (bif bt v 9 then (bif bt v 10 then (132,11) else (131,11)) else (bif bt v 10 then (127,11) else (118,11)))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (113,11) else (107,11)) else (bif bt v 10 then (104,11) else (42,11))) else (bif bt v 9 then (124,10) else (121,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (102,10) else (99,10)) else (bif bt v 9 then (97,10) else (92,10))) else (bif bt v 8 then (bif bt v 9 then (90,10) else (89,10)) else (bif bt v 9 then (88,10) else (87,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (85,10) else (83,10)) else (bif bt v 9 then (82,10) else (81,10))) else (bif bt v 8 then (bif bt v 9 then (80,10) else (79,10)) else (bif bt v 9 then (76,10) else (74,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (63,10) else (21,10)) else (96,9)) else (bif bt v 8 then (93,9) else (86,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (78,9) else (77,9)) else (bif bt v 8 then (75,9) else (73,9))) else (bif bt v 7 then (bif bt v 8 then (72,9) else (71,9)) else (bif bt v 8 then (70,9) else (69,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (68,9) else (67,9)) else (bif bt v 8 then (66,9) else (64,9))) else (bif bt v 7 then (bif bt v 8 then (61,9) else (60,9)) else (bif bt v 8 then (58,9) else (57,9)))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (56,9) else (54,9)) else (bif bt v 8 then (50,9) else (38,9))) else (bif bt v 7 then (62,8) else (59,8))) else (bif bt v 6 then (bif bt v 7 then (55,8) else (53,8)) else (bif bt v 7 then (52,8) else (51,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (49,8) else (48,8)) else (bif bt v 7 then (47,8) else (46,8))) else (bif bt v 6 then (bif bt v 7 then (45,8) else (44,8)) else (bif bt v 7 then (43,8) else (40,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (39,8) else (35,8)) else (bif bt v 7 then (34,8) else (33,8))) else (bif bt v 6 then (bif bt v 7 then (18,8) else (15,8)) else (bif bt v 7 then (14,8) else (5,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (2,8) else (1,8)) else (41,7)) else (bif bt v 6 then (37,7) else (36,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (32,7) else (31,7)) else (bif bt v 6 then (30,7) else (29,7))) else (bif bt v 5 then (bif bt v 6 then (27,7) else (25,7)) else (bif bt v 6 then (24,7) else (23,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (22,7) else (20,7)) else (bif bt v 6 then (19,7) else (12,7))) else (bif bt v 5 then (bif bt v 6 then (6,7) else (3,7)) else (65544,6))) else (bif bt v 4 then (bif bt v 5 then (28,6) else (26,6)) else (bif bt v 5 then (17,6) else (13,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (10,6)) else (bif bt v 5 then (8,6) else (0,6))) else (bif bt v 4 then (65542,5) else (65541,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (16,5) else (9,5)) else (bif bt v 4 then (7,5) else (4,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 1 [0x8d36d084900]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 314 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:1=stop_d_3.length:=rfl
def stop_d_4:=stops 19 [0x2f10c9008894241920,0x1940cc50906400a12,0x104804374833142f10,0xb68648280b686384a,0x1908a0103122a41402,0x33040af248021c8424,0x804248266a01090650,0x50023421b792420236,0xe49e24011a6da10100,0x3b482804258920081f,0xcd40905ca03402124,0x1dd0400bcd2]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=1) (nx:=stop_x_3) (stoph 10 314 [0xe45100918c2fbad6]) stop_cfg stop_l_3 stop_n_3 rfl (by decide+kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:19=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 314 314 19 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=19) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x9000c53a021201f924,0x8ba0072000c50e13b3,0x2120df8e9247244688,0xe458483192b0a76008,0x24053b7a009214f478,0x2e14ec01042822600c,0xa1249e390a21e9e39,0x2800324570a002f541,0x4490142f1001922111,0x8894001912c050906,0x19128050bc400644b0,0xc853b1248049331400,0x214a9d802405001b89,0x1aa9014249005ea9,0x318a540087e9114113,0x3c4a10480380a00373,0x59891a0c8414209437,0x662418421038e0799c,0xd016d2d477a101ce91,0xa6804241921246ea5c,0x349062453a490b6863,0x2342123]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 42 314 [0xbffec6771e7dcaf676,0xd6210d88246d818331,0x3b2b760ecebb00886,0x6c4620b8024eb]) (by decide+kernel)
def stopd5_1:=stops 40 [0x524a049e1ca11a488d,0x4d016d007284240020,0x4041ae7812006ea7,0x100441480205782789,0x120c90500848324410,0x6482804240832c0d02,0x404242da1928a01090,0x93b1064802120c48a9,0xc3628408a84c419200,0x240103fc0224802620,0x330424190808302483,0x241912c0102bc92248,0x20cc102bc022502804,0x57bc4490043770089,0x1af290103ff1064802,0x42057bc0ca10468478,0x88a83147a218632823,0x845420200900468e78,0x1097a1838e0898048,0x8029011a10919811a1,0x36d08010608d086de0,0x93c49021279792808d,0x120090042588e8a010,0x127]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 50 319 [0x84ac2136d633354ac6,0x2f886d617cdb58c6b0,0x45d7a26b1ad610d802,0x57c480248d91789896,0x2a4630900]) (by decide+kernel)
def stopd5_2:=stops 40 [0x6bac140212002960,0x80202001ae90049c08,0xc90200b034084805e5,0x960081fe480240103f,0x105b4024940212017,0x88eb050080091524a,0xc084801baa51402120,0xa001ae9221c8424010,0x224802620d739023,0xd01055c006ba4822a1,0xc51993b082c00629,0x116d00760769c00710,0x65084049c088352029,0x8c2434010739e39890,0x274d00ef0c71d0241,0x8e90847920c64920c1,0x21a048360485a120c1,0x20ef0c90d0241831d,0x63246049060c74868,0x1934090619b484a4c9,0x21398905c993982bc9,0x73120c18e84e6a0483,0x9105ca439890637942,0xa04]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 37 329 [0xf00886d617cc673952,0x1180985f25602ac845,0xffec0dd3fb95fffe63,0xd9c201217dc2]) (by decide+kernel)
def stopd5_3:=stops 21 [0xf864484d00ef0c8921,0xae708e0ef0e738f32c,0x484702f41ce908e041,0x3409623a47020ef0e7,0xd09c4802424b10639d,0x3ba0801c1421120090,0x84bdc911a5ee90919a,0x22e480242d03fc9004,0x20090d00ff24012168,0x748681243b3a6808b9,0x477411799e3401000e,0x1220f0813a]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 13 329 [0xff17ccac14c1d65552,0xe05302f]) (by decide+kernel)
def stop_d_5:=((stopd5_0 ++ stopd5_1) ++ (stopd5_2 ++ stopd5_3))
theorem stop_l_5:stopL5 stop_d_5:=(LevelN_append (LevelN_append stopl5_0 stopl5_1) (LevelN_append stopl5_2 stopl5_3))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:141=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 314 314 141 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=141) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x21401f8e63800464ea,0x45002d09cc52276009,0x3b900107928e9c801d,0x2001847e4a891c0083,0x800518848877200212,0x384006704007bf249c,0x7e48821e23a009412,0xc9144740032501021c,0x1241d11e1cc10006f,0x8025801e7e39874474,0xa5810100fc9204884,0xec8800314ec0808007,0x733a001c276727400,0xa5c9c001c277088840,0x8ba2d4314384bde418,0x60837e3e7472007508,0xf1da1917e3e4444317,0xa9d248e08019a22200,0xa9ca183d511d208307,0x907a95a38107]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 70 314 [0xa19a1c3f1894e06e7b,0x7ece719c6862ec5dd3,0xb296ca99d76ef7ece1,0xe7dd6673fab600ba55,0x50867f3a4213399d8d,0xdcbe22120b374fe4b,0x1802e7fe6256]) (by decide+kernel)
def stopd6_1:=stops 40 [0x608006fc94c42418e9,0x800c8bf2522220031d,0xa4900fc76ad1800c75,0x200403852988480104,0x98803a8110181c2948,0xc2952748440083a8e0,0x1cc38404a71010c55a,0x9cc2b200b1dc6f6100,0x1b2ad808d95a500041,0x708d94e23618ab0871,0x33561c007708d8a2b4,0x18cb0a003396020bd,0x7400672c29d8d55850,0x10790c58c00084316,0x2106580030842960,0x218b000518841960e,0x2960408700852c08c0,0x16041c010658100064,0x72c3800ce581000a43,0x1668006]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 56 319 [0x4201b58024c5580256,0x99553fd8caab3d9355,0xef7dd0e1da1badefbd,0x670e1f8c01287133ac,0xe35ace56ce758ce876,0x733e]) (by decide+kernel)
def stopd6_2:=stops 40 [0x355606446cac0418d9,0x9e0019ab0913ab0702,0x3224256020019095,0x90033560e04010558,0x244018cb0117c99ab,0x8883c7614ec0152485,0x8864474878820c7487,0x90654748e0f1047287,0xa002fb3985afb003b0,0x6a9cc505afb00490,0xa20ea29d800c1a4850,0xc00e62800674e60033,0xc0018490a303c7614a,0x56d24280056ce628,0x400671400192731460,0x8325242800f18492e1,0xc24570a003c8614007,0xa5453b000c95140018,0xe1c5092ce62800306a,0x3614ec012437d2800c]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 51 321 [0xd8acf7638a8ce35ace,0xbe610b89ca0156e00,0x2dc66503703008beeb,0x4c4633aedd76e4fdc,0x1ac66418330]) (by decide+kernel)
def stopd6_3:=stops 40 [0x853d00398a7a006126,0x1b3309214ec00c24,0x124803b877fb003b0a,0x52a003a8a089803a8a,0x27c6d506280371cc,0x7cdc47d2822660f128,0x8c0f1c850824b93731,0xd5490a30ec01242,0x2402485112401cc518,0x731460016952428c11,0x31ae14006314005ea,0x52429d801e490a0718,0xa003c5ea9214007835,0x800f2085001e5a7490,0x22488a071803c825c2,0xe480a000c892028003,0x11400185bd22280035,0x800306aa4453b000c9,0x80092d0628016a4e62,0x92d0637d2800c637d2,0x2889600c62889600]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 71 322 [0x313aec1dd9802698ce,0x126e00d9d760127766,0xbb31bb771bb076bb8b,0x4c55626bb771bbb31b,0x1b311098842623100,0xa88db127440cd242ac,0x226060cd631288ea23,0x74da23a]) (by decide+kernel)
def stopd6_4:=stops 40 [0x10f401cc1965092ce6,0xec012429d8006aa485,0x624880a7600920ef94,0x14249001aa9314ec02,0x3661aa92142490073,0x540071141130071140,0x381398a1bf80398a,0x1c280398e0ca00398a,0xb5418854a10980418a,0x72145ab298a0024d1,0x25a943890072143870,0x61aa7894a9d8f1286e,0xdcc9729510fcf32822,0x1e8d1e3b0a10496250,0xd0644a4123419125,0x6a0034950ef468e6cc,0xdb803b86df2063ac3b,0x3386dc006109505f8,0x1811ec000843023fa0,0x7800c210a08f0020f2,0x18841823c700108304,0x23c005]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 80 326 [0xec0eecc0a796e37662,0x8e82a203bbb381502e,0xa91462463029e5089,0xc441531c0a81760a78,0x50bbb02a266882a65b,0x3a0aa80aa8ebb79105,0x182a202a02d71d0558,0xaa86fd02a802a658,0xac165082ae399e0ab,0xec14e27c41582c0a58,0x19d0ecce1c3f599ba]) (by decide+kernel)
def stopd6_5:=stops 40 [0x840441e3b1134574ad,0x87080883984043083a,0x11089e750808518839,0x6107514b800c212a10,0xb5a670e2fd107317e8,0x3a0033ba303c760010,0x24f00755ce800f2197,0x21280bf171007774,0x2122380041e4a0e30,0x620ec1b94512b471c0,0x620e60f30c20ea601e,0x200ee0020e2cce1c1e,0x250703cc01d43c22e,0x1d47001e80941c6002,0x568e38020244005be0,0x7994e1e618ab601e6,0xcc3403a98079c03b07,0x4038b3387079c03983,0xec1c1e653079862a80,0x2e008067303d00]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 57 345 [0xcc6866b1b9f870d9dd,0x19a1bdd6c5abc5abee,0x3585c333e88d0d5f0e,0x1a199c0187633e8193,0xddc330dd8cfab433,0x866b3ff343]) (by decide+kernel)
def stopd6_6:=stops 40 [0xf080084aae003d010c,0x8d0020ce1cf041cc17,0xc041e43210010592a0,0x1094300e310790cb8,0x425022e0041d50980,0xce1bb0020ea117600,0x65c00209450e133002,0xec840041e4a3d083c7,0xdd801079282531078,0x1e2515304cc0083c86,0xe4a33000c210ab8004,0x520906108928002115,0x88308bc94660018422,0x38bfc41cc0040739d5,0x87420021221de841cc,0x1c00420c386ec00848,0x20ce1c25220e6133,0xe74aa17a00212a453,0xea0d984004255e8008,0xbb3030020ea3010020,0xa8039915e117709154,0x209]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 38 346 [0xc3660c83a333343343,0x6c5667666ccd63581,0x41b9ed9c3866315998,0x73f0d980]) (by decide+kernel)
def stopd6_7:=stops 40 [0xa04247a84135040124,0x33490b697b402123d5,0x2b580b9bc33423583c,0x20859e3b1e5e2b7c3c,0xe9781851d209e063a4,0x223a42620c74842418,0xd7818cb781af1d2f03,0x27818ea1737818cb08,0x468e78638410b0c753,0x590e78730e17378638,0xe71cf051ca3813c39,0x21a38100f8928e01f,0xed08d3800cf08d0808,0x8568468200668424f0,0x3a82049820094127,0x12c6810016498494e,0x68101002cb20411d04,0x314b1dd1820200594c,0x2c83207400b21800,0x2c42]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 42 348 [0x65bb1bdf343109b293,0xaa4ffcc4b518d6236c,0x342d6c8026949500db,0x153ad3fabfffe7fb12,0x2c9]) (by decide+kernel)
def stopd6_8:=stops 40 [0x8909004b024e040121,0xdc9003b5a042401250,0x848024a4807c3b43,0x20048a769216d0076d,0xdb4b020200102921,0x400ed8c03e1da1010,0x60801d2084bcad1bd,0x50a2a185320801da2,0x9c08026071a28ad080,0x81ae28f4081ae5b04,0x8d023000921c6078ec,0xf908c0021811808d9d,0x8460f10c1470800e60,0x3c3b02301737886046,0x536f0ec08f2f1d813c,0x800920a38460012460,0xf3b02300f33b051c27,0xa43095420039823012,0x75c08002a50cb81000,0xc093801e492e1c006,0x5c0819a01]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 78 356 [0x6cb72ab65b296cad95,0x252b04594a2160da55,0x73fab620ba5608b944,0xbb00dd8048c6f7ece1,0x1a15efbad6f7eec583,0x86635a846c6f7e1c33,0x3062c1cae86afb5d83,0x30728]) (by decide+kernel)
def stopd6_9:=stops 40 [0xcd009212a84007924,0x432e0438f008612a84,0x280825e78ecb87001e,0x21c46cea0dd0877401,0x49d41f21021c021410,0x30408712f3a8204389,0x2057820091040af787,0xe700244102bc100480,0x8192828f0800ce0815,0x18ea08f030a4a02027,0x83250d02000c910424,0x65802120c7404240,0x64882620c75340808,0x63a02620c292809380,0x3a824e001852c01310,0x410604006488207986,0x10022bc94660800321,0x20c89280815e011244,0x948083020032258021,0x815e011241982000c8,0xfc00648823c0c89280,0x6bcb004c41af250103,0x103fc00]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 83 360 [0xce86670330356531a5,0xda1baeec401b388d0d,0x6236c42fd8819ac610,0x652358ac40e53206c5,0x7ff62860cd0ce8ab10,0x86c441220d8c3634d,0x2c0180d881b84c01b1]) (by decide+kernel)
def stopd6_10:=stops 40 [0x78016f48823c0d7928,0x3214102bde06488205,0x4886185bcea28f0800,0x8f0321451e0030b7a1,0xc750417378190a08d0,0x64a1e06907504bbc0,0x1d410c1431d41bae80,0xa0f9080032141046c3,0x46841cf1060825e18e,0x813c49020e17378830,0x73c39820e782924083,0xe3c39873c0a9398374,0x971cf0e61cf201cc38,0x468e78730e7920e60,0xe17378630468e7863,0x1cc39e0a3907027872,0xe64039e1cc37e39e,0x52c010700f8935008,0x8381000a959020e040,0x807c5928040401240,0x149208a840073041c,0x45420]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 68 380 [0x9444f6b13241b59c56,0x870ce7a10904c01b1e,0x3316956743b0317ece,0xe1b8c6f7cd0dff9a1c,0x576ab95fff32a4656e,0x2274e55d76addab2aa,0x2ec02017]) (by decide+kernel)
def stopd6_11:=stops 40 [0x73a0092099841c0106,0xc14e61c71d00498374,0xc0106083846ce60838,0x9820e113009307c841,0x1070949cc38e000a94,0xc1d261c7078c024c,0x25e73041c1e6730e38,0x25e671c0061275041c,0x860468404010c08d08,0x1a10e0043823420014,0x1a02019c11a70019c1,0x2ca0c11a10dbc021c1,0x5060849e1d811a1002,0x21200292808d00f116,0x54a581ba109004b0,0xa94928042401260848,0x94340802424cd02000,0x6049c0802401016200,0x810900490202003329,0xf89607b8424012c6,0x5902120402f2d0109,0x810900bc9450084810,0x500848024]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 122 385 [0x99caba19aeeedcab95,0xa1805575dc3bb0095d,0x8495d512867bd2889,0xaadcd6e4f52a3644ed,0xc3b727e88036e61b27,0x6c4aca69b844d20ab2,0x11971c5c0e8474c655,0x48269fe555d616014,0xe467f6b54da0b8432d,0xd91955b2d94aaa18db,0xdd886c46cd175a5531,0xca521b1306ed028a32,0x11a0190a38]) (by decide+kernel)
def stopd6_12:=stops 40 [0x48a9604242da012c,0x12164681007c490212,0xc0808022da58d02020,0x8200f8960404011752,0x1004b2304040242991,0x2501010979d8106f4,0x429904012c0820608,0x4e001ae93040036267,0x39d004902000d73982,0xb14760411b00292c09,0x4903e420014860411,0x40400286c50c093b10,0x150988024813100449,0x57009204c4006c50c1,0x40938006b8a59024e1,0x38d149604001ae292,0xa45f43021c68a3b020,0x629d8104bc51d81000,0x83b8e000c53a837400,0x93b082dd003b00062c,0xce40e8048431d0019,0xee3800664ee5af080,0x382360]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 115 366 [0x1d4a0c88b60ca0a90b,0x2ddc4192085832a4a4,0x8b98df8cff3fcaeb2a,0x20c116c916f19fc5b8,0x8e870233f93b56174a,0xc657832c031819c0c5,0xad6f7dd65799ac1962,0x330031018d2832e18,0x4b195e620660065c31,0xc600cb80c5866b066,0x1ad6f7dd65798c0cc8,0xddd8c0cd80cd1d22eb,0xf3bd220cd0e35a7f57,0x467f34375a54419b27,0x71b1]) (by decide+kernel)
def stopd6_13:=stops 40 [0xb20241dcb621046ce6,0xf270019c1f27001dc2,0xa87001d47044c01d41,0x30b0800e60ed0800e6,0x28f3800ce1c13800ea,0x2573800e6382da00ee,0x223c600ec4613800ee,0xd9803b879478c01dc5,0x4e003b918ce00398e2,0x38b338c34e0039919,0x2420c1621004841820,0x42104bd114e60833e0,0x48de821876849c0862,0xa12702949808182187,0x37440c126364123393,0x85d301cfbe1cf1be16,0x8424e042ea98049c08,0x24e05c12108fa7024,0x82957238d82020a547,0x8cfbe1da8d208b9080,0x46f920dd]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 60 385 [0xccfb8d6b658cff6743,0x70338036b244e85d8,0xb5033a03b5a53ae067,0x6ffece06eb1819d2c4,0xe1ce17f4df61d940a8,0xd8d77f69bbb7d75819,0x2c5]) (by decide+kernel)
def stopd6_14:=stops 40 [0x2020e547073e05f125,0xc08ed08083957238d8,0x608e91bd05c0ed1bd7,0x5c0e97c53208ed7c20,0xe93a15620608d91030,0xec8375b08182364114,0x5b5045ea35c8274114,0x9c41a29240938834e6,0x52e56dc7d1453a4e84,0xb91f4314664bd20b0c,0x2e43b5d16b50314b95,0x49721da70b3159113,0x803a96f45f5bb1f4e1,0x2f1d1a181e3b34127,0x80cd00745cd000ced0,0xd0005241734003c866,0x1003a341878014940e,0x20ca128241941d5a3,0x483283a09]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 29 414 [0x95f6bb00dd2b2bc993,0x27ee6767595cc2e409,0x64829d64fc82e7]) (by decide+kernel)
def stopd6_15:=stops 40 [0x483225094620ca0e8,0x1fc103c73000c89429,0x860812eda020b93c45,0xd90418204f9041ce5c,0x11721fe88b908f0418,0xb93c43220813e439d,0x446c94986446c8c0a2,0xf28ce6441726ce60af,0x4789bba22e7306446,0x881e23a1023c474e,0xc37608f11151c08f1a,0x8f1c08d51331c08d51,0x931c08d5a0082e4f10,0xbd242831cf99c48b92,0x622e48bb8448b92558,0xcb9a01de5b87787397,0x9103c423c913a0835,0xf24af603e4908697ad,0x1fe4811]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 31 415 [0x969ace35ac0117c85f,0x9c7c5ffdc63599e6b1,0x8f93ee98ce2264d47d,45]) (by decide+kernel)
def stopd6_16:=stops 40 [0xf21fe48b91172408f9,0xcf9a04881e24af0639,0x73e445c917222e4831,0x5bd0041de7a820ef0e,0x801d2c0524ad147f4,0xbc003a5818895a22e,0xada5228fe000ada4b,0x95a22fe001d222fe00,0x3b7c000813b7c0a4,0x1048423fc003346dfc,0x70911b70915a28fe00,0x11b98915b711b4019f,0x72488ed248af1d3989,0xd00790d2488684ed1e,0x20c66920cd0c74dc46,0x802209d3e31063a731,0x2418e96808005ca420,0x2809063a49063074ec,0x502418eb241a61d]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 45 416 [0x1f326a3e4f8f99351f,0x9d9ef6b33662f98025,0x5128f519152fffd9ed,0x7cc8a247f322a50664,0x378c68c88d8c8a0761,0xb789037]) (by decide+kernel)
def stopd6_17:=stops 40 [0x18204eb241831ceb,0xd20800739d21de18ab,0xc74920d68e9484831,0x4083252483603a5a12,0x61373a63120c74c62,0x1831d29a0481064a49,0x14a479c9020c949204,0xce9a04831d2481061a,0x4e91e72418e9241831,0x5290418524e9241868,0x4880820c7482001820,0x1077863a423c1000c8,0x3883183a41189863a4,0xc9115c418e99d8831d,0xabc4186c4c9c462a18,0xb862acc04315672218,0x90e18632f3120c6598,0x73a23a43fc0223a4,0x90619b3a46049063a4,0xcc483224a4]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 50 418 [0x361b217cb9a2b59c56,0x3191110805d44ac4e6,0xfb205ee0100d802567,0x29bc5c445f230d9ec5,0xb59ac45f17ece6d14e,0x1b62691]) (by decide+kernel)
def stopd6_18:=stops 40 [0x3989063a73120c8909,0x92418e4ce9cc48319,0x921c30c64921c30c89,0x924417274857924474,0x191063a53409064494,0x342948f3920c892924,0xd2003220814a490644,0x8f001912122021911,0xc88e918100882e521,0x4484949800c89090ef,0x3980220b9427305780,0x864474e6001911bca9,0xe20c749bb804474989,0x2383bca70c6225587f,0x88a8200748e9c08024,0x51d08100484702f472,0xe8020041211c083bce,0xa39477a14728e0d729,0x739c77a29f39c706b8,0x292538e31929c77a0e,0x8a8e0401211c]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 74 346 [0x358523fd8984598bf6,0xd704833e02ea035a0,0x7fb0fe0d8148fe0d78,0x1ad05f05d806b017c,0x7701b101ae01ab01b1,0xf6068cb035e0352581,0x8354581b22d606907f,0xb301ad2c0bc00d602f,0x5a05ec05e417c1b001,0x3003be836a381b40f,0x1b51d2836e4aa836c,0x300036a381b6081b5]) (by decide+kernel)
def stopd6_19:=stops 40 [0x70200828e1bb040121,0x1493947021293944cc,0x100414708082394702,0x5a008005ca4211e38,0x8e04542729498e0401,0x9ca8ef4638998ef463,0x434266865920434286,0x169280421640e90cb2,0x400e904b7e56849820,0x10c9da00864af0cf0,0x400b2520800e29da08,0x165844741002094c20,0xa4820054676b404008,0x6920588e98c080102c,0x7492c45492042527,0x31d29a04800a4a6712,0x3a49560076920028,0x25256d02400c24b089,0xc9003ae81200412324,0xf0073877800e73ac45,0x2702001ae94d00e]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 43 392 [0xa71370bb03ffb95955,0x41b901b808599c4cb5,0x909506e806e006e825,0xd080dd80dd8aecac1b,0x941b401b81ca8452a0,0x4e0688]) (by decide+kernel)
def stopd6_20:=stops 40 [0xf40039d29040035ce9,0x2a5007418082007482,0x2429256a4242927682,0x2120041292400204ed,0x84805e4a423c900335,0x2090b4240031d256,0x7b02524843401dad09,0x509db40900c0929201,0x81004a4915095a4811,0x4a6812040082c21fe4,0x21fe4801d222e48100,0xbc18e94d02402f25,0x8243409000c74949,0x74a68120088e94d024,0x445c9003a445c9000c,0xee08019a5ee9010043,0xdb4a410a486d9da5,0x13b440412279d20801,0x20ef001ce94880825c,0xe1822b68020ef00928,0x88e9c41ae56e2f456a,0x12c4]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 85 437 [0x7a037833270bea624e,0x716b3037c333329583,0xf06fc34a4a2ad5a512,0x2b955948c41c014c45,0x17c7f16a908837633b,0xbee0700b4ae06fc511,0x2f8382037003822788,0xa4f97c20e100dc89a2,0xe108e22f838203864,0xe15ab06f40708b1c14,0x86507102b3ac2f981b,0x3a6411703887]) (by decide+kernel)
def stopd6_21:=stops 40 [0x147f400e71150088e9,0x52087a461da3ba00a6,0x57c1101894c2049862,0x971876b4049880c584,0xc5241086a61896023,0x76867821874c604988,0x530810c2c94821c518,0x11018596111d044062,0x30b29208a8c61dad0,0x9da08c6c6164363022,0x880c0db4a4404106d,0x6412e293a087ac81b2,0x6433c11636433c1263,0x10a78408e964da1024,0x2a2b8e08ad0cf0460f,0x680882e54593668088,0x98246429da022090b2,0xf168126097232d9a04,0x8c2b60441190cf0580,0xe0871ce90a70cf0474,0x2f33e424c11799f219,0x360cf046c86782]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 31 408 [0x264dc4dc4c1bc01933,0xdddd9555c99d0326f7,0xbb9c4c9bddef7e2eb5,0x4f7]) (by decide+kernel)
def stopd6_22:=stops 40 [0x84082f4e90cf04b8d9,0x82f4824211e082f4cd,0xc204eb4808a94f8680,0xf3a670220d3a42cc83,0x53e61020ad3e610246,0x8e65e824712f610209,0x5c8cb60414a411904,0x32801100ad46410529,0xba08e64b9400825482,0xba087b571bad810f69,0x720825771ba0b70569,0x102768ee822c477411,0x1660883c2052924166,0x1220f3a44e410409f2,0xcc11d2909059904a52,0xa42cc1100db4a4e6c2,0x825c92741101870db4,0x82208ea7c8e4a4207c,0x4402b53108f0473a66,0x9f3b5a020952098b40,0xbd0421a12a7e1210d3,0x972c]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 34 414 [0x56e2713ded89b89ef7,0xbc09bff7b9367aaaab,0x6071807180714733c1,0xb2aa93713ec0e31]) (by decide+kernel)
def stopd6_23:=stops 23 [0x411538c49f809734bd,0xca417232d810729046,0x208cc604402b519041,0x3763023993e6302095,0x3741153ae375b022a7,0x412a20a6e821050ad,0x3a30440f93a10440f9,0xb09516127c5842b49f,0xea812a40dba8402b4d,0x2549f0ed0ad27d73c7,0xc62c2b49f5d11f83b4,0x18b09527]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 6 314 [0x7beddeef7555]) (by decide+kernel)
def stop_d_6:=((((stopd6_0 ++ (stopd6_1 ++ stopd6_2)) ++ (stopd6_3 ++ (stopd6_4 ++ stopd6_5))) ++ ((stopd6_6 ++ (stopd6_7 ++ stopd6_8)) ++ (stopd6_9 ++ (stopd6_10 ++ stopd6_11)))) ++ (((stopd6_12 ++ (stopd6_13 ++ stopd6_14)) ++ (stopd6_15 ++ (stopd6_16 ++ stopd6_17))) ++ ((stopd6_18 ++ (stopd6_19 ++ stopd6_20)) ++ (stopd6_21 ++ (stopd6_22 ++ stopd6_23)))))
theorem stop_l_6:stopL6 stop_d_6:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl6_0 (LevelN_append stopl6_1 stopl6_2)) (LevelN_append stopl6_3 (LevelN_append stopl6_4 stopl6_5))) (LevelN_append (LevelN_append stopl6_6 (LevelN_append stopl6_7 stopl6_8)) (LevelN_append stopl6_9 (LevelN_append stopl6_10 stopl6_11)))) (LevelN_append (LevelN_append (LevelN_append stopl6_12 (LevelN_append stopl6_13 stopl6_14)) (LevelN_append stopl6_15 (LevelN_append stopl6_16 stopl6_17))) (LevelN_append (LevelN_append stopl6_18 (LevelN_append stopl6_19 stopl6_20)) (LevelN_append stopl6_21 (LevelN_append stopl6_22 stopl6_23)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:943=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 314 314 943 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=943) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x72bd60023c41c464b9,0xbb908c97252a3e8047,0x2749c1192ec2001193,0x25d821191874820023,0x1dc2c60041dc31a23,0x196e2c60051dac858c,0x8e945172ba63f8588b,0x54bd5d51fc7bc2003b,0x86d764bd5d71f486ca,0xf9e452a5e90d902f4,0x92c0010b00eee410a4,0xe9c0010a77040010a2,0xca4400772ee8febb63,0x3b1ea52200398a7e2d,0xa4400770035f8ee291,0xc9f8af5df1bfa722ef,0x3900107d441078fc]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 63 314 [0xd94aaf73dca6717d5e,0x3c3b59c673d9a500b,0x67b30b73ddd65b67bb,0xfd100b9eca5e7dec03,0x95db882e7031097d2,0x31e199d74d74c0a0]) (by decide+kernel)
def stopd7_1:=stops 40 [0xd100083c960011f8fe,0x440018425400407a9d,0x28c424c3a2001093,0x8008fc77720020ea88,0x9101004f00080e13b,0x3d8272007f447400fc,0xa77048800f2581007e,0xa82043c4009504001e,0x820e88012609100064,0x604880802591003c3b,0xf1cc139003ba23a007,0x800ee0800384ee0803,0xb4202fc7ac4f85e9c8,0xb42020e13f420f8823,0x3a2f6206297afa2023,0x257bee457ba0e12f79,0x72f08de70384bf383e,0x284b34722ef444007,0x8808]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 205 319 [0x33d7e462ea89943666,0x9c8c4a27b865b4bbab,0x2e2faad9fa06bf50f9,0x169cd75fe7e0131684,0x6bb3bab0dc4126f663,0x6cee6a57b6a7f36b4c,0xae17913f462565070e,0xcb0ca6a35c51225671,0x224a5b395166884def,0x8170da42e5728bc92a,0xa373ee076f7d88df4a,0x257896ada42117d895,0x81f08bceb5ed2ba9c7,0x36f7b58bd42e1f506d,0xe303b3886c4281872e,0xfdddaf2c8049db2f3e,0xfdd42ae76a8b609dc9,0x8902cecf5594eecb5e,0xd42eb13843650b3f13,0xd5730b9ed9d49d8855,0x73f8e01711aea]) (by decide+kernel)
def stopd7_2:=stops 40 [0xc7cf23c5ef200a0ee,0x3e437e2ff9062ee202,0xa3bf16e1bf17710322,0x1f8fd1dc8b71d1011e,0x44017f10100209c820,0xff900207d801f32fc4,0x1e3b6200447692c802,0x11e4af007bf1dbc80,0xa559238023c023d95e,0xf52ac307a95e10e1e,0x4e383d4a71c1ea5786,0x4782001ea7685187a9,0xa56af187a91e48e1ea,0x192908701f8eb041e,0x1bf1dfc80063ae2020,0x64793ae2000c892900,0x1c03f1ce0037e3ac00]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 143 344 [0x967999e4e2db4b8c4e,0xbba015acf3133d6886,0x39ddc41216957fee7,0x694670841e3fb55677,0xb8ccf9b73dc1dccf31,0x7283548e441cab6ac5,0x2635e998d9af4e3112,0x5e27225bd19cf66f55,0xc2655c46b1a666ccc4,0xc672b3ba99b3109848,0x6cfdde2da812b38d45,0x21b238b5ba92763125,0xb38699967f6250906c,0x47638a2214b170bf65,0x1e73d9ef]) (by decide+kernel)
def stopd7_3:=stops 40 [0xe3b90039c744040125,0x8080051a4a38023d9c,0x1204012de40028ce78,0xd0403f1db109003b62,0xa2020041290400384e,0x32bc444015fc805a3b,0x2c802bf9002075801f,0xf0f1045680201c2779,0x84ed05f861da1e240a,0xc2be20220312904303,0x22030eb1f318578888,0x92030384ef2591857f,0xd0440384f91f10440e,0xf32df91d395f1096cb,0x7ccbb111e440f31111,0x6220e5cf221d2f4964,0x62a881f2b04c551ba2,0xce098976104c401dc2,0x25d2b]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 156 352 [0x5c5dd2a78d38f45ce2,0x96cac59d8f3eee7d59,0xb400b3856329a2e95b,0x93a5059cd49a5caca0,0xe7c1690a446e7f7158,0xe0b4849372a0b40cf6,0x9ce17b4febf333b389,0xd8dcfd24bd98bdae7c,0x6367ee076379dcfb81,0xb6b282d27bcebb9f07,0x5a871333b5946dcf7,0xc9fd26727e0b512b95,0x94d4aca0b50eb18199,0x2d402d214d46e54dab,0xb381ecea4efeee5770,0x5e2cce3520dc0e4fc7,0x58f7a8782d602d658]) (by decide+kernel)
def stopd7_4:=stops 40 [0xd64ba30af1310040eb,0x7710892e9762624061,0xed211105d8d18010,0x861da42200af1a304,0xd42003b8844615e346,0xac21b2747d41103e47,0x3b8a55517a1224364e,0xc101000bb4b0005dc0,0x4002ec825270005d9d,0x8f0047820bb2031290,0x15e3ad16e11e308f0,0x5b00168ed1011bc404,0xb1dc3805a39c006b47,0x47f3a91fc5246f0168,0x83803b841c0083a91f,0x210700749bd802bc20,0xfb8010770210718748,0x1590057841f700730]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 97 364 [0x7005c42cce8799eed6,0x8c40e1d8c0170dad83,0x3696c3776b763005e9,0x663cabc69500a40288,0xcf0e1cacfe36567baf,0x538030c5f10d96ceca,0x86af4f5be32bf4fe97,0x5659402e6b949d6f33,0x25e3eea5703b2b97c6,0x149]) (by decide+kernel)
def stopd7_5:=stops 40 [0x23c564b17e2b298bf,0x6820cee0f9184787c8,0xbc46c015e1820cbb00,0x20ceb600020ced11b1,0x19ce0030419d610e00,0x19da0020cb1dc38004,0xfebca3f9888de00504,0x85884196ebd23faf38,0xeb063c519a31e23e57,0x78488a33560c788f99,0x3a4519a23e1d2578c,0x748a335608f87499eb,0x1d257840e914768488,0x88f84893eb0eac9f38,0x41dcb03d48f581e247,0x44c6f2c0800ee5800,0x1deb01003b561c2fd6,0x23e00af58008]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 108 369 [0xc697d6572f7ba9f6ee,0xdb6f1b6274a50d6d89,0x30fde50dadd630cbe,0xb538430c83631861d9,0xf99e6f3802af9fd829,0x58d6358eabc3679da7,0xf6b181eccc1de9ac63,0x790dcb0dd0cd29a5fd,0x4028d55bae9f0ca3af,0x29daeb4bef97df49de]) (by decide+kernel)
def stopd7_6:=stops 40 [0xaf580861da0072caf,0xc1cd27c72c615e23e3,0x6fac0498dd582964fa,0x3964f88fa627d62620,0xd580ac1bab02f48f4c,0x5893e8fe3fac6c08d,0x27cc747f31d11f2fd6,0xd2047f5843e4fb611f,0xc284bac284fb61cb27,0x423d67427d60034672,0x9600106f2c5eb27d66,0xce581001bcb000833,0x61c27d604146eac080,0xd04fac5ed27d63e23d,0x26d60627d60050672c,0x160e27d606]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 116 377 [0xa7fbedd6d3dd6718ce,0x156e2db73dd3dd2fef,0x3b81d9e741dc6b19c0,0x1a88c47735acf4c9f8,0x54fbcc480d08483e22,0xf3397db870dc81523f,0xf4cf9189c48251a01,0x789536c4e94a199572,0x13792aa1083dac445d,0x315a9f2a5556dba5c0,0x25b56352ba33397c01,0x257]) (by decide+kernel)
def stopd7_7:=stops 40 [0x66ac0400dd583897,0x21c0196b001e335630,0xac0018cb5800319eb0,0x98eb070031d60e0067,0x28cd5808019ab00051,0x8f8033d6002067ac00,0x10c3356001cb33d60,0x5823e30cf5828619ab,0x7ac0528dd5839630cf,0x8dd5808294dd585f24,0x8f9beb11fc9f5863e0,0x23e4fac31d27d618e8,0x1f1cb27d624093e63e,0x42448f5f11bd7bc6f3,0x502449f0910f523c3c,0x3824401a338a04892e,0x742048803382440083,0x1c09127c20488a3]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 101 396 [0x2b5510b8c2cc95d2e2,0x4ea8289d7865b1507c,0xbc28a515b8289d3a54,0x2a0f865a0ba5b08dd8,0xa2130a2f452abf0cae,0x719d696de71ac28bd4,0x9c5e5b299c6b18d2ab,0xeee6c6b1935a70055d,0x4aa9518d633d32a540,0x1654024ce53]) (by decide+kernel)
def stopd7_8:=stops 40 [0x412200cd09100a0ce,0x412230cd0910028cd,0x31400a8ee0911430cd,0x51dc53b2a3d4a00547,0xa92c0f10020eee801,0xa92a0020f2a4b18001,0x9261c0042a49800610,0x6040f10077000a310a,0x810e01525411800549,0x3802a4982000ca92a0,0x2a3b820054292c08,0xc820ca8f9d00151dc7,0x517a3812a3d432a447,0x870f12ac3c4f15a49,0x12bc3c431561e218af,0xc428ca71c1e2538e0f,0xaf9802bc3c41003b43,0xed0f10040ef00bea57,0x80065494f800a8]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 107 370 [0xbd8012ba817a09c6,0xec195017c1c0ca80ca,0x7e1ed9c1962182fa3a,0x5817f0c0cb0b6cc1,0xc107a50302396d983,0x8395060cb3dd6ecaca,0x1cb2a0c30e0614b030,0x4c4831002f03acf706,0x703165818a0c0c48e6,0x3832c4b7418d150630,0xcc8eb0330581971d2b,0xf0c1990197256795c0,0x5d686e335b9ee525cc,0xc782f832e031c5b59,0xcd0]) (by decide+kernel)
def stopd7_9:=stops 40 [0xc0802a494006548929,0x9402a3b990200a92c1,0x15164b02d402a3b84,0x802a3b402a20592e04,0x82f551da14e0951da4,0xe47f5f71fd20c117a0,0x5ff1fd7f47f5fb1fd7,0x6e2d7d8bd282d600ee,0x63d4a0b580398a17d9,0x53b801a2fb3b8a0b5f,0x3398a001833b801a0d,0x84a8a761833d4a0018,0x1dc33a20bb006841,0x3497140068c24c2ee5,0x674b7ec00d1dc53b00,0x1549cc2ee5001cc50,0x41aa9314ec00d24c50,0xc1cec8a003b8a003,0x140060f628]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 88 410 [0xe75c2e42e10d048256,0xab80cacf3ff9d3fbbd,0xc862e1bb0baba500ad,0xa109bcfc3ba6ba6358,0x31097d237e8020d37,0xe2009b54017005c417,0x3338c24e00ad713802,0xa04df6ec020cf0a60b,0x2ed8449c0170320]) (by decide+kernel)
def stopd7_10:=stops 40 [0x3b8a300076146000ee,0x18ea2800f1d85001e,0x24b3b87140073140,0xe2800c1cdb0a00398a,0x770ef94007714ec00e,0x7714003667714001aa,0x1cc5004c3b901400,0x2800ee280027ce6a45,0x3030e728006d4ee215,0xfb0a763d4a4a307b14,0x660f529d8c1ea52b16,0x986a97a3bfd8bd2836,0x8b72950bb282265d8d,0x34b73811fcdfc7f29b,0x99ae70a3f9c18fe505,0x1b535ca0b296d48a10,0xda93e42a4264f9409f,0x1268]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 119 419 [0x824a12315d9104aecd,0x339980ddff891a6989,0xdc0b8d27164be88499,0x34ce1fb41f092c958f,0x1e7dac8428166026bb,0x295521bb3285446a20,0x24c9d31d36ecc376c9,0xe998d8d4177d37d00b,0x24b5cf6e14fd6b81ba,0x24d42b5c01bb23305c,0xf5185cf71fbb47a044,0x9104eb277bb5a8]) (by decide+kernel)
def stopd7_11:=stops 40 [0x398a1c497a50e1cbd,0xec00e72802c1ccc8a0,0xa76007b14001aa7394,0x851800398a000d53d8,0xc72140078e628c001c,0x1259cc50006388a003,0xa79cc1965001cc500,0xf2800e629d801cc500,0x6cce62800354e61d,0x2800e62818600e628,0x8a00089398a0098732,0x8854a00398a1098039,0xca0024d398a001b539,0xec5035461ce53b0c39,0x4f52928354f629da51,0x8f51df29d8f529d835,0xd53d4a76987aa029d,0x2950b32822659941b3,0x50dfcb7]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 148 447 [0x68752a890746fb7662,0x288ee6bb32954762e0,0xd1a85d185953a88d42,0x55334136026aa34482,0x2a8d654ca34dfa69a8,0x12494fa648d378265,0x14aa8944d44ac4c576,0x20a71468848eacf450,0x27530a50996ca356aa,0x654489d1287425e27e,0x84e9e9446a8502a10a,0x4c9a83500517a23a6b,0x9e51978a327946123a,0x18a7eb5c0d78a5a0cc,0xd576cf2112bb71089,0xc125ae10dd98844e93,0x428ed60402cf48ab43,0xe4ac095db3c]) (by decide+kernel)
def stopd7_12:=stops 40 [0x52dce0ca16e50e04b7,0xd4d7215284266b9438,0x892d4a1c396a509346,0x34770bb840077143,0xb2b0034770019d2bdd,0x77300068c258c0d1e3,0x9800342b69600342b6,0x9d7001a33801a0c93b,0x6003478c2581c600d1,0x800d1e43001a3c1929,0x644950718034790cb,0x6bc94003419125000d,0x3093003418c25400d0,0xee1c00d064a4c3801a,0xbbd0034612e0033a68,0xb8eea800d1d5e801a3,0x33a30af48500570035,0x1db50d1f64bf50d1f4,0x6dcbf1b7c857b008fe,0x2fc]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 92 486 [0x6040f900f9069a77bb,0x5617c33a0f680f980f,0xc53f222eb4a8833273,0x438ba2462c63455463,0x7d0068a28e30a2bd5,0xfe2bd540883e803831,0xf50dc4bf6fec722762,0xbf2fcd44bf07d86fc1,0xefa0fb8e7d14228cc5,0x22e931951728b40fb8,0x1883ee03e8336f166e,0x837308d81f817fa60b,0x7e433db91e0fc1761f,0x1def07e80]) (by decide+kernel)
def stopd7_13:=stops 40 [0xc6dc0083b86dc4ecbf,0xf08f0020ee08f13b27,0x84784787d91e11fd09,0x20ce08f0020de08fc,0x83383ec9848f08f0,0x7f40168ee6031f4984,0x725a3b5137215ec0a3,0x35a3af20aeda3b46e,0x20041dc17e02d1dd9,0x600045a4b0404415c2,0x1845a4a80083d692c,0x8c45a4987001169260,0x1d695e4c60201dc002,0x14be42bc0083ad3bb2,0x14b80107714b80107f,0x740032277243801077,0x2c2fd105717e801077,0x61032295001078645,0xc8a4c380081914980,0x28c4]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 153 506 [0x274386e233d979c6b7,0x4bedbdd81aba6a7de6,0xf9189c4c1d1a01f333,0x6bb650bbc4d5730d4c,0xb5b97d2f6cfd6199c4,0x86e80c3bb21b526008,0x33f897359189c68b67,0x6637417b67870dc46b,0xb380e04c30e426408b,0xd8cc110b134e171061,0xd3bbae9374e66a89ad,0x5766743226f7b7ce32,0xb436627133afe1995,0x120b0d44ccca666f13,0x1466369c64d086cce6,25]) (by decide+kernel)
def stopd7_14:=stops 40 [0xdc75f90af0032700ee,0xafe80201cc75e0041,0x1cc5560041dc5579,0xa300076746000ee09d,0xeae800f1d9d001e3bb,0x803b87740073740018,0x3bba004893bba155,0xd093cbbe80261dc83a,0x5c4bf171c857b038ff,0x20ee17113b2fc2fc,0xe0010751c0020fa171,0xe8dcc02f47840083b8,0x201da8a390af15d805,0xa01d79057601da3739,0x20ee0bf0100eec81,0xf404b180011012c0f3,0x4049800611012a0020,0xc4af48b0100ee1c004,0x9945]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 108 524 [0xb0091bc6066f3ff30b,0x2e7d90afa42110913b,0x9335542eef9f0093bb,0xde16cedd5fef57933e,0x4affbe2746f7657804,0x89636adc937ab7d216,0xcf00c3a539a313dc1d,0xa6578b40c34e6ac616,0x858db86c618649e511,0xc31b2720a7b561b609,0x6ae85ddd8c36a17b10,0x5d83]) (by decide+kernel)
def stopd7_15:=stops 40 [0xe48d1712fc7845c4bf,0x751c0100fa1710100e,0x2f47840403b8e0080,0x76879802bcf402f584,0xa01d600f403b580080,0x402c770e0100e7001,0x7079802b83cc0403b8,0x1dcc00403b1800807,0x68075003d00ec007a,0xe400201dc380403980,0x247f2ad805d808130e,0x1bc3ecec4af60b1fd8,0xb48f2bc3ec884af60d,0x841d7483ec4eccf0f,0x8815d3f0c84413e1f7,0x884af321102ba6ea48,0x60f4b06e440ae9db90,0xc8720833c6e7208]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 117 537 [0xecaf00f859adfdeaf2,0xdbe90b257fd2f5d9ae,0xecaf16a1864dbb3146,0x7620c3a4934c4af860,0xe18357bd8061886c61,0xc6f89c2468db87c69f,0xb1090b00e86cc12b18,0x6c8170e8484237a130,0x6b7b5dc38781bb30b0,0xbaa7328df5cceee927,0x776eb754e651a5cc0d,0x1baa26ceec32]) (by decide+kernel)
def stopd7_16:=stops 40 [0x5750d491c8205752c,0xc857c2c820eb321c82,0x500493107764dc57ba,0xbe17e7624f801cf107,0x10612e61310573088,0x83b9005f80108705f8,0xdd482fc00843925400,0xdc17f0841f60041109,0xc2bc011095e17e1001,0x1260041d4c2a2f9108,0x85c6f4971bd25c415c,0x4ec0084380084993b9,0x4259084ec41f680,0x184254100083c96046,0x41dc1070010930400,0x890773a0020ee00f,0x376e0827c5f40083b8,0x40041f7e8417f7041e,0x301078ed8]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 74 555 [0x7336eaa19356f766f7,0xf2f132774d75c5ab7d,0x3b0c02f7e7aabce87e,0xe6622cd46c2e18b313,0x68c662f650d50a26c4,0xdd95ed66f0b6621254,0xbda73e8cded39f4633,0x9cdbdd1b99ecd9ecd]) (by decide+kernel)
def stopd7_17:=stops 40 [0xd700083c86dc0020cf,0x204c00421c0041579d,0x5a801077158801077,0x20b21c004182c97,0xacc41dd480082c872,0xd420020ebf40041de0,0xc258c041e3b2100107,0x9dcc00089896300020,0xa580040fc9dc0040ad,0x207e52c600040ad,0x10192771918010773,0xb80041dd700083c870,0x7001064a775c0020ce,0x38c00833838c0083c8,0x83c612cd80041e4b0,0x83d312c400041e4b00,0x64a586460041e4b000,0x432e0010792c0020f0,0x1078c952cb80041e,0x184224a838c0083c86,0x610892800]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 103 558 [0xbd95e7b299f26cc9b3,0x6e16b7e66e87e2f7bd,0xecc024b24c5d9ccecd,0xd2456ebf35accc5557,0x9993d9389ec9afe022,0xc08b51166c130b345b,0xa9c6a271689716976a,0x2cd208b311a2ccc171,0x62b62cc6dcba5f2b02,0x328c24cf92e5d2f944,0x933225bfb3995817,0x73689bf2]) (by decide+kernel)
def stopd7_18:=stops 40 [0x1845e4a000611792a,0x184184ab6000c212a0,0x844c4a90000c212a00,0x41849b60e002126001,0x2930df8e0021261c00,0x640380084987001019,0x518849870011312,0x3620ee0014622624c8,0xad4ee005fe20ee009,0x83bbd0010612e002,0x1075420020c255e8,0x41dc1b2004184ba1,0xa441dc00415b9dc1b2,0x30020ee002371dc004,0x1274ae2b90020ee25,0xacaec0083b8024f95c,0x20fb852841f50840c3,0x61083ee1082c7dc24c,0xa1083ec6561083ec36,0x8aa60bf842171f6d]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 99 574 [0x8cce5f848200499cbf,0x90c7199dbecc24201d,0x48638ee12281220e0,0x30920091c091809107,0x4940b8612195f84921,0xe117b5ad6fccc1bd8,0x24a058484049612122,0xd66cccc0ded9849838,0x4049a39822f424938f,0x70c24c1c2fe848a048,0x248161aafd7fa09388,0x7fae733faf773350b8,0x84a00498049e0b2118,0x24f2dc5]) (by decide+kernel)
def stopd7_19:=stops 40 [0x11fd15cc17e60620bb,0xfcaf5713ed8af49f4a,0x6e5c6fb611b8df6191,0xe8ff4928c9f61b1fc4,0x2040401424cc3e3fb0,0x40029424810100509,0x43801424c11d005093,0xd0826a08f50826a5b8,0x10334bd38c0bd09e0b,0x28f9080831f270f17a,0x4206447c9c0c5d840c,0x917ee831761035e3e,0x8fd01f0bf681001ee1,0x202009e04245e84240,0x82007eb40808026a11,0xb42622f4100f87e87b,0x1181e3]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 102 590 [0x9e7727cfd36e12804e,0x6fdf64fe1f5c34ff6c,0x948094416f76b797f,0x2882edf41985fe8b17,0xcfb03b59684a40b5a1,0xf63b55cb655a0e6ec,0xb2ad340f6566d3f72a,0x2a0b553b55d1f094c5,0x3bcdab69b563e12a81,0x1f9b3bb95b0384a66d,0x6569ab47d5daabac0f,0x5a5]) (by decide+kernel)
def stopd7_20:=stops 40 [0x57b07400ed60f0af,0x63078568460f0ed29b,0xed09e001dac8230009,0x76b029b0076840178,0x8c019f7020033ce300,0x19a00ed080111da103,0xc01e436e0400790d08,0x7878ad08f0f1da1038,0x47001e3b590400792c,0x8774012b641021c025,0x2de57843ba0075840,0xa42020019297818af0,0x949c0018eb080030a4,0x584001af2521000644,0x2ac23c0c75800c2de7,0x18eb64100064a9e06,0x9873c29c20e7873ba0,0x420e04012764107004,0x83810049]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 156 371 [0x5f0ec2f96d29a5563f,0x1b262f7e5563f86cd9,0xc812c168fc25702562,0x4b05a19236b6d6f612,0x8967bb0be50964578,0x5b545aa9954a0d5861,0x19a1b265532a565066,0x3b38d0c21201d825a2,0x431d344c558ce32d8b,0x12e960970096c5b096,0x5adf425c2c12f012d8,0x60980b04bc04be04ba,0x7cb330c97ab13146fb,0x20261219897a098009,0x613201319664263026,0x8a9cf70ce2a06ae366,0x45832a621330132863,0x84d204d01213387150,0x9a8dab72b95099c73d,0x2d84d64a1340e5b6b0]) (by decide+kernel)
def stopd7_21:=stops 40 [0xe39d0039c20e002925,0xcf08d0800cf1c7001c,0xb420200f12d082e600,0x579c00f0ef0801e0a4,0x8f08d00f0cf00612,0x2de15e2e601e19e11a,0xd0401e1dac803c3b83,0x1c11d260097007828e,0x604002167720089802,0x3208005258c8202009,0x1dcc8e003b993a0077,0x1dc10009e9cc1024c0,0x96040400b25c104940,0x7040028b258101002c,0xe7400b1dc11d002c9,0x100044964390040059,0x8e002c77043800b25c,0x1a8b21c1026401643,0x212007784151007304,0xd020039c]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 159 617 [0x6e996b45d2a3d4f64e,0xd56184da0d84d82b0c,0xe65b758c1370a84d81,0xa5bf38c136965b7595,0x9140c049c4ccfd19df,0xb84944d0c26f19fa7,0x8013786164160831b3,0xc03a121132d8878213,0x2d5f50f859873fdbab,0x138877d6f3dd9c1388,0xbc27209b4515ef32f4,0x763acfcfe484e60bb7,0x7f09d46b6f6ac13a0b,0xec2fb7f7b7b42c2762,0xc1687e09e009dc9fde,0x1dbcb6ded5bcf6f613,0x4b45144bbd69fc2720,0xd72a394b6a83f4309e,0x3984b32b85d955b55c,1]) (by decide+kernel)
def stopd7_22:=stops 40 [0x4b420200292901f0af,0x96042400ed0848100,0x508080069a58112020,0x43dc1003b5a0404012,0x6c60808025a0807c3b,0xa10100909684b82007,0x57849c00e7040241d,0x620076ba0028ed1570,0x8c52581048400a4b02,0xa3b424e00292508008,0x52bc55c00a3b499c00,0xfd802bd03a0076800c,0x739c0120ef1d100578,0x20cf0044a578588400,0x881802bc4bc6f09901,0x87f340800f61c10057,0xa53c080800a4e0200f,0x78d0202009a0404002,0x24e007b040403e2]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 160 618 [0x9fcab2b492fe50b565,0x84f62dab626a84f438,0xe09f809f4da13e0d72,0x3d813801371a1b2daa,0x27d02803684fe35ca1,0x44b672a2c27b02810,0xc27c15b35b41418485,0x13e8a84ea12b72d9c2,0x2b4d9596925596ce16,0x84ec2a14204fed04fc,0x582860285290a10945,0xff60a201b16dfd050e,0x1b42617985e13d1634,0x433304f4395e60a24b,0x752bdd95eccc2f7051,0xee5b0bc2782184ee23,0x6b04f20bc55437eb59,0x9b553f0a1cf050c2bf,0xeeb6ec9aa1458c3513,0xa304fd86a3b939b54,0x5162d]) (by decide+kernel)
def stopd7_23:=stops 40 [0x375d003f024e002934,0xf07c84006f0411b2f8,0xcbe082525f04113007,0x60f0ee08c0f1d8104b,0xe8025811802009604,0x4c4b02300010696046,0xb007704f000ee08c00,0x7704003f2770429,0x61e002581183c3b0e3,0x81005e3b0278007604,0x7e52c08c0a6c025,0xc001d810e300096046,0x18004b023001012c38,0x77046002425812e1,0x770438f0077040cd,0x38c019d7020033ae04,0x3c96040078525810,0x2581001e0a94b03742,0x23b0e003c77200800f,0x819a00f2581002]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 173 651 [0xd85a3bfbe60a34bb2,0xb70d6bdeeee993f32b,0x51c598ca17cafa52bf,0xbb7579a555acee388,0x7b4af153a742f0a3cb,0xdad50a44b0520436bb,0xb2bc54e9d05240bed0,0xa1471686d6cf922fb2,0x2643663f305207bf2a,0xcbb0a580a54b052805,0xb43259b2e950c90a5,0xa6417852a3a742f0a6,0x8aa50a58178dba7560,0x18bd9f26eec14b8af7,0x471c22e9d336070dae,0x1bb05344374eb846c1,0xf285385a1853643e11,0x80a749556fea183545,0xfe28853e03672890a7,0xb60a7494185402b6ec,0xda1853c035547a06ac,0x1b72e959428e029f01,0x544182a125]) (by decide+kernel)
def stopd7_24:=stops 40 [0x38f00792c0819a00ec,0x800f219702003c9604,0x1e3b02071803c865c0,0x3c76043800f25811e,0x792c0800f404b0e0,0x2541001e909604b84,0xdd0810e012a0810ee8,0x2a52a0810e0020d2a0,0x200810e012a0810e00,0x43804a82043809895,0x1cc1021c0484a825c2,0x95c1000b79dc102bc0,0x325411e063b800b7,0x85254101000c940404,0x325410006149404001,0x404a8e000c75043800,0x24a02000c892a08003,0x4a02000d792a080032,0x40af001922080035e,0x616f3a82000c2de95,0x47400325411e063a80,0x3742000c950]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 184 675 [0x1762a586a9031794a6,0x2b3fee240db5a54026,0x9e5a641da1b2656587,0xb796889a00832f1226,0x359fda8650c89a1b30,0x60a0099cd70c9ccf9d,0xe19438668f288c50d,0x135132673240c8d865,0x344d4ead1a26a24ead,0x45e6d9422fb1a81351,0x236596c68dd89426b0,0xd1b503facfdd0da836,0x2c09084d368362828a,0x62d09385c362e091b6,0x26267ed99066a86425,0x627ce8df48b0a2c288,0xcd86c99f3a30a8643,0xaccf8bf1550331ac92,0xc653a34212b39ac]) (by decide+kernel)
def stopd7_25:=stops 40 [0xc1529504001820d2a,0xd312a40100064a8200,0x25412e100064a82000,0xc29820e787304001a4,0x40124083810049873,0x2924083800a49820e,0xa4c37e1070049820e0,0x820e74012608380064,0x80041a4c1ba1070049,0x93041c002a526083,0x93041c02624c8020e,0x1261c7001cc1071c0,0x4c12e1070049820e01,0x7040061277041c0242,0x2342003b8234200788,0x2006213b8234200338,0x5cc019c105cc03c438,0x401e25819611e1dc10,0x1e1dc1003c1496040,0xa4ee0801e054a5c1ba,0xc3b821c00f12e00f02,0x7003]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 205 726 [0x3250da1c306cd8d876,0x8646b8dbb34d86650c,0x35c52aa469a6ca3462,0xd274a42170928adfd2,0x4ac6ec9028135d90df,0x649a54a77a74b21750,0x44122f1735918aee55,0x6576a9433ae94a1ca1,0x19108c32a2eac26a37,0xe5124e2160ca6e2e56,0x893dd9432737a89c46,0xe947230c8e45c6fd1d,0x15f1d919a28c562734,0x50db5fa68a86cfc34d,0x4cf9b6e6c39446ab34,0x4e150e1ce153851479,0xcefbd55b16d1e711b3,0x44d3f52d8d789304d0,0x4ae26961ac8d68b079,0xbbb195e761ab2fd379,0xd4e3286caa2655afdf,0x5794c503213035bf4f,0x13f]) (by decide+kernel)
def stopd7_26:=stops 40 [0x704b807877007900ee,0x7877003092b803c907,0x786704680786704680,0xe0a3b010078760b980,0x8474012e4001e1dc01,0x803b832c2009087065,0x21c11d0014f4b82311,0x73042400ee080053e4,0x1dc1007c3b9a0400,0x1004b02020029288c1,0x2c08080054a581ba10,0xc08080484b90040401,0x48109003b021204012,0x3dc202009634080802,0x404012c080807c4b0,0x2425812e101004b23,0x270039826200770404,0x4a1001dc1055c01dc1,0x141069604740052583,0x292c080054c4b0200,0x2620]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 247 541 [0x617004860a6d21b343,0xc405a67950b840b480,0xc351953a0b8cb7305,0xcc9d05ca2a1848172,0xedc2e92185ce182e6,0x150acc961b0d50d587,0xea030d030c030b030a,0x15a1f428f255b59682,0x50c3c16c861c05d42a,0x1b0ab33e4b2d850b56,0xf45e18810d4ea542eb,0xb3aa85d806144a1889,0x7d2ed4acb670b0c2c6,0x506180bb2b28624126,0xaa7535861c2a1768d8,0xfe4861e585fbd3cab2,0x8542b5254eaacd6cfc,0xc580c540c500c4c0c2,0x2adacb4177018b82f0,0xd018c818c0184015b1,0x928dacb418d818a018,0x31c02ee150adcfa189,0x96ce1618a018e82d6c,0x959431e090a085da95,0xde361418a818f84add,0x4aaa9d4190018e0a85,0xc16191019089e50640,0x361920a5d06460b0c7,0xc31d171a0c7c0c9416,0x82b805e2d3aa0c849f,0xa80178620064c05e01,0xa00c9c0bc0705727d0,0xe8bc32903113eca60c,0x686d6745f77632bdac,0xc0ca857b5ddf83292c,0xbc1b5d8c1960e0ca,0x2f1250ae83065a062,0x32e]) (by decide+kernel)
def stopd7_27:=stops 40 [0x812700149204c400ec,0x5700292c2670800525,0xa4b06942001496041,0x7704002a425812e100,0x761d9840077040018a,0xdc8023a009606eba00,0x973a0100ee38e801,0x4b825dd003b82055ba,0xa773a0120ee08e8048,0x800ee0860a57040060,0x664ee0841600ee0dd3,0x46cae0823600ee0800,0x21001dc1056401dc10,0xe10019c1f210019c1f,0x20e41dc7000419dc57,0xa1001dc1044c01dc00,0x2a4ee08002a6625894,0x29cee0015300ee3800,0x800ee08004a4ee0801,0x55804382540077203,0x802]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 256 699 [0xd03310330032f0c42f,0x238833203113e8bc32,0x6b3a2f30668066605e,0x9b84b5866c066a3ac6,0xd3359dbb17866458c1,0x7765b579a10a0ce071,0xdda18676067406724b,0xbcc0b50b158ba517d,0x3d2c19e0df57833915,0x35858bc33e2eed0c3,0xb335c1742f0ce80bd,0xdfebbb7adeeecaf6bf,0x33e033b27fbbb0bedf,0xa82f0cfc85e8d66668,0xc0ede3a2f32a17a816,0xd002615a6bb4a6e7d,0xcf017da15a373ee076,0x5067a0624436d2ade0,0x2e956455f0dc1a00d6,0xcad76642f602d62c52,0xcb232868238d41950a,0xace35065643f06843a,0x1a19eb48f52ed3381d,0x4aae3ef0d10682a586,0x6582a17b816b962717,0xc1a09ef583451a0af0,0x9eea47a3068a06883a,0x49f42ec6686a7f0d0c,0xeda162f259f5b305f0,0x3030674983864c3461,0xf6d3585f25a4fa0d18,0x22f9618393e85ddd8c,0x805f60d1cb05f41289,0x430d1c76e834]) (by decide+kernel)
def stopd7_28:=stops 40 [0x20fd803b900401210e,0x20fe803b82129803b8,0xc7004c3b82254803b8,0x2b820e8803b8c9c015,0x3b820008990870e880,0x3b82002c13b8794200,0xee08700484b825ce00,0x771c002de771c0120,0xa771489c00771c1e30,0x771c0060e771c0076,0x771c00582770f29c0,0x770f0840077040f30,0x253b82c42003980409,0x1cc102640484382002,0x77040123521c1067c0,0xee0825e57040025e,0x94ae0838200ee08206,0xac01d810ca401d8118,0x9f830af681061ce10c,0x20214312]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 146 830 [0x492da1cb687765687e,0xf5ddad7ed78183861a,0x96ea92ab4d95686cc3,0xce96ea7f0d28f7d8de,0xd2921a3069613bf8d9,0xc069a2061c4d60d30a,0xc0ec1a8146d069e069,0x3467593566b0d3ce7d,0x3521c1a316306a259,0x6a035c28da340c353,0x186a8069458967ec67,0x54278312068c5252be,0xc5e7f06af870d24a0d,0xc5c3562d7ed583562e,0x3aa9ea186ae06ae320,0x657e04734493a2628a,0x21a609b8be886b02bf,0x16ed7ed4d946a36f7a,0x1bed95b7d55fff834a,0x6b2]) (by decide+kernel)
def stopd7_29:=stops 40 [0x3dc10c3b5a04043125,0xc60808625a0be0c3b4,0x1010c909684b821876,0x92849c30e7043241da,0xaf40e861da1270a18,0x6483bc744615e3f63,0xc894615e1621061ce7,0x30af6271bc26464833,0xd024a3d8704615e206,0x202949a0405285270,0x24e942934093a51ecd,0x3f5a044c7b9c1cd2ec,0x1d68101264d420af82,0xfc25c1263763040499,0x6717d03a4c6ea60c52,0xa1024c11f2206989f4,0xe14e1051da14e1011d,0x385d8539c2bc29dd15,0x125]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 92 858 [0xd56b24d28b545edf55,0x58593593d58b27bac2,0xdbb20dbed5f4376279,0x7005c75ffd95664137,0x3b807edbeb89fd2fae,0x78fd3e9f0ecffaf601,0x10b5af7ef4f16af4f8,0x60110bad0e9eafb72b,0xac0d5262bda4e8eda2,0xf73b2]) (by decide+kernel)
def stopd7_30:=stops 40 [0x47efc2c5fb40858f7,0xb26a112022c9e0411d,0xc7e87b822c7eb40808,0x58bf8c1011647417c2,0x10858d740e8b1ba18a,0x82f4ed082a208f50b,0xe82f4af0817a28ed08,0x9ea0ac48374e05e95e,0xc0e76811f1ced02054,0x4907bb4081567bb409,0x681171eed9a043dda0,0xbe15efbe17e1bbf0bd,0x3e17bf2417ff3815ef,0xe04788de8fff1717e8,0x428e908f810a4a424,0xaf811da1010ae094be,0x10cc9fa76e1011da1b,0xf810549da10]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 127 627 [0xcd9dc7d5cacaf1f572,0xf0d7c171f5b4f572a7,0x5cabc5ad7a1af8ae54,0x4b03ebb3ac4eb172ae,0xbcaefa18709ff360d7,0xf6d5ab861e53ddf553,0x83285b2940f6fbbaca,0xf1fdbb2a1b01772da9,0x2b5daa2793f9b7deca,0xc440a2c20d88706c27,0xbb5a74d770d700d640,0xfb743631d60d900d8c,0x559dec1b206fb77e9d,0x564afb86242baa776a,0x1765b2da]) (by decide+kernel)
def stopd7_31:=stops 40 [0x80889cfc0858608f5,0xea07c08ed0808294fc,0x123a089a4bd1fb045,0x117a802025c8ea06c1,0x73e04938e8822f4c9c,0xa1010409ea93e17a10,0xa10106d9fa102cc11d,0x87aa40520fd7c9011d,0xc1256811f02495a04f,0x6ad02055824d5a0405,0xad9a04049ab4080a42,0xed0f7f85eb40809726,0xfd0f705c0ed0f77c08,0xfd3b90808ed0f70520,0xa1ee08204f5080916c,0xb826293b43dcee411d,0x48ba7e87b825c7e87,0xaf817c3f6304f87e84,0x7e82f9c0ed7c0be1d,0x17c9]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 151 869 [0x9b1ead74d942ac2ec6,0xd64f5621b0ba9dec2e,0x58ac7727ab009de95b,0xfeee27f24f4ddb8657,0xce4a573b5653968ee4,0x69eaef5594eecb5efd,0x54ef293fb2e277e6cb,0xd6ab57951a78b989fd,0xd2acef6fbbacafaec8,0x4eece5b4f5a49a516a,0xe56d328d7de4c55c95,0xcefbb89e2fefa9ded6,0xf2b69956a4469eb7ae,0x39dcbee4f28f685c78,0x5f952884ef4da84ab0,0x422e3e4f16a9]) (by decide+kernel)
def stopd7_32:=stops 40 [0x47a82f8b8fd8df0bd,0x3f2304043129e044ab,0x9182020e54f0202189,0xc608f8125a1010729f,0xd8c101704b633e0476,0x8202908ec608156091,0x86f411fa106f411fb1,0x63024ad3f46f4117b1,0x3b19b04048e824ad2f,0xcfd62b045ec6080972,0x6423a092bcbd08092b,0xcf90421320dd080842,0x2847c089ad2908089a,0xa12ef811da1073e049,0xb5f029076847c0a425,0xd080b8484b425c1703,0x6eb1684047e82e120e,0xd0820608f90970ab04,0x172098bcbd2c50808e,0x25db0237440c1]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 153 644 [0xd368ff22c35f09e5f7,0xdd3d6abd3d71f16627,0x36b170ab0ba570a8f9,0x2ade86d04a2cec36c0,0xdc2d27ab1774586da5,0x3c5934f5fde9e2c586,0x69566836915c586425,0xb80db4a577a0c8816b,0xab79aa9e1ad042f90d,0xeac36b2c2ea77b0ba7,0x4f561b6163bd2b7ac9,0xb0d8a2c5ab86ce58ee,0x3b0da895d764e77627,0x583702e8b7a1b796eb,0x5a3f4f766ac4f0dc4b,0xb75560c90706e606e4,0x614372090dc40dbc3b,0x35b02872d6fb8bd677,0x86e803c57b931435e0,0xdd027]) (by decide+kernel)
def stopd7_33:=stops 40 [0x432f20dd0853208fd,0x23b4223597a53208bd,0x23d47242023f421638,0x5927ea58822f48a420,0x27208f9045925e8404,0x385d4f6093885cf608,0xc23e9c73849ce8f509,0xa3b5f0ab95e1277039,0x51ba7761051daf9d0,0x419da57e1051ba1f21,0xc51ba108ac51daf850,0xab9ea1050a29ba1074,0x934093885c52681270,0xa11f4e1492849c2ea2,0x933be1476849c2b824,0xb1984146eb18841476,0xbe157147684148be6e,0x5c2ac51ba1073e1492,0xcbc8374b1420a3b42,0x46352f45]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 113 805 [0xdd42786e03f351f572,0x9e4ed2b86ec0b0dcc0,0xb56f5c7d58bb06ec58,0x8eedd6cf8f93161bb9,0xfdc1b1160de0706c23,0xee1b196fae5a60ca44,0x4fec6ba1b20e7bfb74,0x3dd0cb007b1d703dd,0xceb1e89ca07b1ae9db,0x622d761b080eb43320,0xd7b0d8cb1dc3791ec3,0x7bbaddd83641df6ef,0xb776ba19b80f6073ae,0x75bd070de80de8bbb]) (by decide+kernel)
def stopd7_34:=stops 40 [0xc374314bd0858e28ed,0x14bf7c18a579c0c52e,0x61564f862c82fc2ac3,0x4bd20b745eb1b8fa76,0x75c0ed40f9d1dae866,0x3a906ea00ab746ea0,0x3a59be7476932ba2bd,0x7457962ba2bc73e747,0xbb51d17a80314bd2c7,0x723fa074b8dd40d9d1,0x5f9db9c2bc2c5d16ec,0xb1d8def882caf38332,0x2fdf0ac95e2b21525e,0xce15e2b320bf0ab159,0x1f21564f87c9c2fcee,0x4787cbe23c3e4e13e,0x57e709f0f9e]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 138 891 [0x4d6366da85133899f6,0x7d3edeee5b532abe1c,0xc41579db2bc28f2af5,0xc3685137969bc0eeca,0x42157831759d385104,0x62eeecab317776b4bd,0xeedcef6ba0ed022af7,0xc01b189ed9e7418395,0x9ac0cc0cccce999989,0xf4da6aa5aaf022eb1d,0x9e7796ce220b3cd74e,0xee9577d1f7ce556eb6,0xdb9da7fbe93bcbd8d8,0x58d2ddb39e44def7]) (by decide+kernel)
def stopd7_35:=stops 40 [0x5788984197a57fc08f,0x4cbb1cf820ce763d7c,0x40a5379f08995e704,0x7f63f1fc2052ae379b,0xf876842dea1c2ed904,0x6c12a1befaa15ec863,0xaf1fb7c5784a8b8df,0x93ec8e3fb228fe3f7c,0xb085b934ae27db134,0x4eb89f4691fd9247f3,0x3f8e8f02bdf0e895e6,0xe3ca1564fb268fec96,0x59d6709acbb7c7241d,0x120ef1cf8e1cef8e13,0x658a70af3896a5d9ce,0x1c3292f4704e17]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 105 894 [0xeef67730a1c08e2166,0x6c2d6937117b8bba74,0xb31187d7766637677a,0xba5bc6c77b5dd36ebb,0xe00b368b9ee1c10ed,0x7bb674bdfbd93f0e08,0xd60fec4bdeed9ed92f,0x5c7786acefef3bdade,0x7fff62f1b5a5fcd9ac,0x67b4ba53bb7db7d7bb,0x6d4d239ed3db399fb7,0x1c19675]) (by decide+kernel)
def stopd7_36:=stops 40 [0x92fcb1ce15e70cacbd,0x8c270bf257385b9c2c,0xe3ca3c65f9488f197a,0x6e60e76a5e8f19de97,0xf385ba329c2fd18ce1,0x9869c2dc7952dc9f64,0x2f4e32897a77a5824f,0x23e39c73e80739c653,0x24835c2c427039c2c4,0xcae27c2c422e35c2c4,0x9e44bc0af7c44a57a5,0xae133c2419ef826641,0x9ecaa11f19e1067e41,0x91bdf08195ecae11f1,0xbc40f815ef8704af65,0x40c9f32be0568e0f02,0xc25cefc9f29d17c2ac,0x3610327]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 79 845 [0x8119ccf2b16dbded6,0x419eee59eea6573d07,0x8eb1d0d4cb06a43838,0xcb070a33ec1aa01c2,0xbab06ac3ad673d830e,0xe5706ae3aefbcedae,0x3712caf86de581de54,0x87f60d5f6e1b916338,0xf5cd121bd160dcc17e,0x1ba0b4e]) (by decide+kernel)
def stopd7_37:=stops 40 [0x92f52ee413e53b209f,0xcb65e843295c6e8420,0xa00ee65f1fd9747f08,0x4014259a093cbbd04d,0xa00ee24f00a0ee26d0,0xa3a740014a128d02f,0x86000eed00051f1a00,0xd9a001e3bb43000766,0x73680018ead000f1,0x4bd3bb4187803b8768,0x51d1a000a3ab400,0xa7400987720d000eed,0x28f9d12851f1a050c3,0xa5f822e59847fd061e,0x41dc26a00af663045e,0xa12c1350400ed4801,0x14258c0f283b12020,0x3c0050773004]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 63 885 [0x7143832d4dbde5f76,0xfbdeaec38603862f7a,0xe070e7dfa60e18e7f9,0x70e070e07120710070,0x38c398710071607140,0xe34fb7bd070c071a18,0xc39fd0e340e200e380,0x16f7a0e3437dfa7438,0x3a95c9254aae770793,0x250e1ce7d2]) (by decide+kernel)
def stopd7_38:=stops 40 [0x9e00283b187800a12c,0x675c00a0ce017941d,0x283b00225076071805,0xa10cb800f284303340,0x50080065095071803c,0x40030a509402001942,0x3225094000c89425,0x81005093000d794250,0xa50920e040142483,0xa0ee1c014064a4c38,0xa50941200a0ee1350,0x50962004014258080,0xec24080284b04d410,0x41d91810050961200a,0x982575400a0eec401,0x226a0861da26a30af0,0x507e261822f44d4517,0xcaa0fc665045e820a5,0x82f7c5a2f599c7f041,0xa3f]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 54 904 [0xe400e3c17e536594d,0x981c782f87247d0e44,0x872454741ca01c881c,0x3ba96e7ac4a9c4fffe,0xc812a755cffd0e3c95,0x4ca8724071c07224a1,0xb0af7532db5dfff93e,0xbc2839509f6]) (by decide+kernel)
def stopd7_39:=stops 40 [0xf17be08173e0cb4bd,0xd0e30cd276e06693b5,0x13f709bcf1ba4de78b,0x90c8851f28af17b983,0x7ce60c88dd0cd0c88f,0xc1177e035e3e4106bc,0x9041725d857822e42b,0xd03176903176082e4b,0x60f9d80831f21b0176,0x834c3e50020c7c820c,0xc820d68f9480831f20,0x31f2083603e5a020c7,0xc18bb04184dcf98c08,0xee706147c861460f99,0xf0831761ce3f8ea862,0x1810c5dd40c5d9978f]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 66 917 [0xdd6669797267b5c956,0xdda7699e3fcdddba3f,0xacf6227b3dcef549ae,0xcf671d06597d58d62d,0xd7f5204c4f66cd62da,0x63339b3b37620b3e6e,0x35accc83]) (by decide+kernel)
def stopd7_40:=stops 40 [0x89bcc1911b61866cbb,0x4578f91c30c88dbcc1,0x4bb0af445da2bc5c86,0x4460f9d81911f2882e,0x21914c3e5006447c86,0xf91810c88f9481911f,0x46ce60c88f90c8866c,0x223643223933e73064,0x41725c857a22e470c3,0xf90d78c1f21fe18bb4,0x317259618bb0ff0d78,0x3c10c5c864c52e4b2c,0x72ec32649761931cb9,0xb0c65e5dd60c5d860e,0xf1d80b76838b70db8b,0xc1c08f51c0851f3407,0x702307ae]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 77 923 [0x8ed262bb8f1fe93536,0xacaac741966740cd49,0xa6ec4167cdda92316d,0xaa68892eb1fea7a358,0x3a44d5343fadb33c7f,0x3a94363090fe747f9b,0x6e5b76ce1b4060241a,0x313be989cf]) (by decide+kernel)
def stopd7_41:=stops 40 [0x3d5a0e047a8e0440f3,0xc0881e340117a38160,0x47a8e1460f51d38b71,0x8eac5b8e1d52dc74e1,0xdb8b71331c4f8e845b,0x216e392023dccc47f1,0xb7a038b7a03811ee39,0xc08f51c0851e23866c,0xc08f51c08324f51bf1,0x20b93cc702987aa01,0x51c0ad1ea392023d47,0x7a8e043367ad01c08f,0x93c47021373d630e04,0x1927a88a8e2dc7020b,0x9965b88a8e147a8e14,0xcc70649ae386ecb71c,0x951c1926b8998e25c4,3]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 73 918 [0x338c1d28e9ba48ce7b,0x80748074c13ba90e98,0xa1d28675da429ca874,0x1d394bdbaed57bbaac,0xef1e60ea40ea075376,0x87565db83aa16b96b9,0x3bb1e60eb00ea074b4,0xd4067074e074e07561,0xa5ee90ea4a4eef61]) (by decide+kernel)
def stopd7_42:=stops 40 [0x9896e3aa16e39334b3,0x4902147c8e4cf2dc71,0x49182f76122f490a2e,0x20c72fc94c2f50122f,0x4097e48817618e3f9,0x400f90588b90ef1fc0,0xe4156007e82f45ece0,0x5a2f4109497b081003,0x122f49602f5a122f49,0xf4902bc7c921372f63,0x7c820c72f49020c73,0xf68122f495e2e49022,0x684bd1e7245e920c72,0x20800409fa48817248,0x84782006ea40400827,0xd01002098]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 139 941 [0x51fa49595251f294ce,0x677b8fdb74612c7e5d,0xaa634c6a20f76ac7e5,0x391c7a954a688de160,0x68157b5575a5d42ae9,0x556d9559952be13916,0x7cb1f58aa55bd73662,0xc78ff1f270ab226922,0xb92a3f812a6ec431f2,0x918fa0556736154ebb,0x244f563eb455251f22,0x1fcc374d47cd55832d,0xee4d1ba69520aacf8f,0x58b3a0abdaab3b81ce,0xc6426531fab552b172,12]) (by decide+kernel)
def stopd7_43:=stops 40 [0x7a0843401fa083bcbd,0x1ae3f823132f411509,0x18a93b891173e8517a,0x7f0d7145ee21b12771,0x7e53e3ffa29f2fce44,0x34c647f3171fc00879,0x1dac038cf19b7181e3,0x76b04800ed60788,0x800ad9dac00603b5a3,0x40082520800fc9da0,0x4c00184b58560076b0,0xb7c003076c26000ed8,0x15e28fe001dfe004c3,0x20758032d2bc51c0,0x2d602165688b802bfc,0x8a3b000768a3b0f001,0x78002b676b00065a76]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 83 960 [0xdaabad2f41564a2246,0x695a131b429ad63c7f,0x4c9d4af7733cd66792,0xaa36f650d9aa072b25,0x50e5571e4e96c9a53d,0x78041932956660deec,0x3d9ac9a5393f06f76c,0x9eeec9eec41b3294e3,0x107536d64be]) (by decide+kernel)
def stopd7_44:=stops 40 [0x878004129f0007e4ed,0xedf002d1da93c003b5,0xedf000cb4ed147f000,0xe9f0019aced669f000,0x88bb0002b696f80040,0x474e6004788bb00076,0x54015e800223b40221,0x340183b41066803a49,0xed13300478dd802bc3,0x57dc0400ed0028324,0x808019a00944af26f0,0x3ee002067dc0028cdb,0x36e0025133ee137803,0xb438c00a3341071803,0xf1da9001e3b491e2,0x76d60078edf478ad9c,0xb71db5001e3b61003c,0xcc00f19a4a678ad007]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 88 970 [0xf1b2249ad9ec6dad8f,0xb33e3d43627b4d2ac4,0x942cdd581bdd82f601,0x5395cb2a6556965d7a,0xa6d2b2959caccd4acd,0x699d6c15293b0514b,0x66e81ec34528395a7a,0xa5941ab109065cb6a5,0xb2b06cd503776a54c6,0x9761a9598a666819a5]) (by decide+kernel)
def stopd7_45:=stops 40 [0x6dc0088ed0cd0088e9,0x2b438c022336e00446,0xc0111da900223b4922,0x8e1804466e60088cdc,0x866800c93b40222074,0xe30cd0066dc0cd0066,0xa19a00ed2550078ed0,0x600f19a37600f1da4a,0xf1289da4de00f1da26,0x803c86dc0078821a00,0x15b7001e251436e137,0xe216559e19e2b442cf,0x389495610f5801d610,0x3000c6784380dc7584,0x800c8852520115e3b7,0x19a003224a49064476,0x8006bc94e60019121a,0xc000d7929c41af1da0,0x2bc1003a42bc1003af,0x165802b4]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 93 975 [0xfcbb052b2d36a52965,0x40f500f4c0f48cb29f,0x43d2259558b0f580f5,0x57ff2ec14ac3d307f9,0xa5b49754a97d6c14cd,0x40d95a9596a06696d2,0x54a0c3d701ec152b4d,0x524d579d399aed4ca,0xb17ec9565943fb275b,0xca661ec81ec162fdbf,0x2c5f87b05991a76eb2,0x5fb214ed56c14cc3d9,0x87b431f596507b437e,0x7b624542fa474df]) (by decide+kernel)
def stopd7_46:=stops 40 [0x4002e4e904002e4eb,0x8ab240831d678200ad,0xa000c75a40018eb241,0xec04003252003603ad,0x4003252080063094,0x240831d2080069894a,0x4a52020019292418a9,0xa5a02001929040035a,0x630200192904003604,0xd7883156080061374a,0x3a40061461299c0031,0x1852538831538830a,0x1ce578ea800c75ce0,0xeb0065e57c20018eb0,0xc88eb3c30c55d40018,0xc336758c0800c75920,0x3197980064485800,0x2bc948e1800c890bcc,0x8af1d20032]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 164 988 [0x24a3b7ece2fd8ac4f6,0xe6c529ab4854d73d55,0xebb50d9c8d34196d6f,0x1b86c5617d2fab18b6,0xdbf6750833ac1b3848,0x9a68bf5e29951b6251,0x7521a0928edfb391a6,0xe0d99dc69b7e29d532,0x39117c8c485f2b16d2,0x2244e365b506ac4226,0x42a2ff8362c7f07c24,0x4d285445f80542a949,0x91baa2a0d33d4497fc,0xb8b7d56664e50e8c32,0xd17ec56c92ac52dbe9,0x411b0bea3558ccd844,0x1687f71eb94a17c436,0xab60a6fec5fe3c0365,0x28b4745f631271]) (by decide+kernel)
def stopd7_47:=stops 40 [0x882e4eb0af0088eb,0x191184a76000c8929,0x1914c4a50000c89290,0x64494920c88e900,0x64494800c8ad2529,0x12520032219b4a4604,0xa53980064484e60019,0xe1800c8909001911c9,0x44172748578044748,0x35e309487f800c758,0xf800d7929c41af1d20,0x5800c74965800c7587,0x800c74800c98a7496,0x10b0c55800c98e749e,0x1839ceb0019324eb,0x5800c65e75d60018eb,0x738e10b2bc006dc7,0x340015e3806039da0e,0xb070200928e0400525,0x810020918e0400c24b,3]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 144 705 [0xbc080c030f74b5885f,0xa8583e0019d0f7cb07,0xe0be1f381f30b6df87,0x816081408120810080,0xd081e081c081a08180,0x22082007a8239054eb,0x808260824072610d88,0xf69d8a0f98b082a082,0x41805f105cb082c6d8,0xac61064101c17c3e70,0x1008360834080c596c,0x6020503f8816081208,0x20e9cba94e8917ec20,0x3941ac87f10741070,0xc40d2c3f883e63c41e,0x20803f881e081c63,0xd04192c2088420e021,0xfec0b1c10146c2841,0x10140b2021284210bf,0x2c20016c310b241084,0x84222ce101820e8401,0x884639d2aaf4508045,0x61f4425042402ea1ca,0xabf442704261d2ca17,61]) (by decide+kernel)
def stopd7_48:=stops 40 [0xc08060495a0e040125,0x381002090d00400ed1,0x24a22a00af1d3801ce,0xda3a70014928e0028c,0x39c717f94e22a0051,0xbd14e3bd1839c70ea8,0x78e8400e71d5801ce3,0x8e71c252578998e006,0x9344a700662578e01b,0x1c9010049c708594e3,0xf4070200938e4800e7,0x211c0066ce7a03801c,0x37e381004947020029,0xe0401251c080064a4a,0x2e5231c0804c49500,0xd24a3920200928e040,0xa4b4070200928e0402,0x630e0401251c0800cd,0x8005ca423810013749,0x1151c00e71c0]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 123 988 [0x7b109c10a07524e955,0xc9fed22148f6775395,0x8487d10a870852396,0x424042b1ec4250eca7,0x3475d384253e885838,0x54cc53cb4ed8a9d2b3,0x31292217021696b56c,0x3a5cdea1dad4215821,0x547554a21392b2f4e3,0xb10c0872aae10bc71c,0x31c7953a54fdee55b7,0x61d2bd9e15f4431042,0xee3c43404330432042,0xdc10d87086a39eeef,0xea44381eceea74a771,0x21d0f621c821902140,0x854384381cb64ff71e,0x21887650]) (by decide+kernel)
def stopd7_49:=stops 40 [0x70014928e002832525,0xc939c72658039c454,0xc941c70dd8039c77a,0x41c4cc70031c4cc700,0x72668038ce547000c9,0x39c75400738e12929c,0x29c7004cf39c700331,0x921480028ce710b0a3,0x2001469282001462,0x51a4a901000a3495,0x408efa80028ce78c08,0x64811da19648af0cb2,0x79c1003b432c915a19,0x6865fa2bc32fd183bc,0xefc429e56b3682007,0x8021a2be00af15f040,0x868af820076a0049,0x15e3d200c1df18126,0xc03719f5130033c7a4,0x108595a0842caf4]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 53 1067 [0x10ec727744e10c427b,0xc895e6a71a57b10f0,0x8662754f2d4a21d8e1,0xb10d04ca9e4a10f070,0xbeab0e572bee10bc74,0x21e928b9458daab72b,0x43f0993b4a21f0]) (by decide+kernel)
def stopd7_50:=stops 40 [0x2bc42cc15e21628ad,0x801dac8100b4960859,0x74b20400825230a0,0x8b4af0cf005784982,0x6a0801da16a0801de0,0xc7fc015e16a0051da1,0x7788e802bc4741003b,0xb25a030163bda002c,0xb256801002c8682006,0xc9608e820076820040,0x96b40400b25a0805a2,0x4c60400b21a080602c,0xd20400b21a080102c9,0xef0038a57801c53077,0x1633ea002c67c20058,0xb19e2a600b19c037,0xb19e16200b19e29a,0x938822b49c4115e31a,0x4e260af2711456]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 98 1087 [0x12641773d8d70b2b03,0x600ee147489f3ba142,0x9fece5b216e5b274ff,0xdcb73fba34ab86ddef,0xfe956ce1bb4a53f97b,0x952ae9fc9ce954ff69,0xfcb630cfe44ad94fee,0x4833faa61713a74373,0x1caf59ca1b7be7f700,0x7468efbce7b7bb206]) (by decide+kernel)
def stopd7_51:=stops 40 [0x4a42400ef1a70400ed,0xa02408025a48100149,0x1dbb09003b49001474,0x9876a02400ed2400c,0x800639df409003bc90,0x52480103ac006395e4,0x4af0029257a4040052,0x1052bc3bc015e0020,0x20045e770227300770,0xdb381003a416200748,0x7482ac00ed05e801,0x2313a43641003b6102,0xa53b41001293b4100,0x1b8ed40080104a4100,0x330076822530076820,0x5300760fe820074822,0x790057820046a76021,0x909003b521204012d1,0x2402d1da]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 148 1099 [0x7c9ab4a4d6b72d958b,0x294a5e7154d512a523,0x8f94bd1ae91b1748ab,0xd708542a3d738cbd23,0xddd52aae95cc1e9194,0xa3449d1a19356e10ad,0x2e95ed526972b2a68f,0x871e6b38f28caafdce,0x91a0caa999c548ab0e,0x1564a934f051ace2e6,0x32d9c2e82afb44a569,0x2d63de362748655749,0x54477fa80908fb545a,0x6529d72bc7bacacaed,0x52f989a2d6dae5b2b1,0x564d6cf29af1535bc9,0xf71]) (by decide+kernel)
def stopd7_52:=stops 40 [0x4b4900c076b42400ed,0xe76c62400ed8c48100,0x25a48100bc94920026,0x49020018e96d024080,0xce481004b41000c73b,0x684ed240800d0a5a3,0x5e3a4902004129040,0x40031ceda04801da48,0x400684ed1e72400ed2,0x373020076920040e92,0x1da0870c019b981003,0x252d2570400e58c011,0x76820029276a404005,0x12d0429256a404292,0xb4b41000813b632404,0x5208006d9da901000d,0x493a820076a4040082,0x4041003b41000d3209,0x6847820076880822b4,0x2261006684782006]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 197 1000 [0x46316ba35696ca9495,0x114894466046504640,0xd20fe5288d008ce12b,0x4b0b1f288d40fe5288,0x823186b5188d846b04,0x34022786b514af6233,0xa511b4a446c1cf62,0xcc5545d2b9ec464045,0x7a1198e3e511a41fc8,0x11945b1184955c788,0x39111b8113410a411b,0x545293c470046f0d8a,0x408e208de2e946c52e,0xa1288cc08e208e608e,0x8e016374238823a823,0x7ca23503f91d888e20,0x46116e56710f823b1c,0x218ca3fab451944720,0xbc08ec2b965c793c25,0xdc370342d6d5759988,0x11e072b10d42117c11,0x549a5cacb48b56672b,0x4fe23c0ba513a51180,0x3db9f11e45ce86e7f7,0x76708f2124dca88c23,0x5886c14acf2f13436b,0xab9447b09e23d0cf2b,0xc7886e16f9423112]) (by decide+kernel)
def stopd7_53:=stops 40 [0xb341003b5a02004121,0x1086803b41077803b4,0x6b37822b4b3c1003b4,0x482001ca7682005427,0xc080082a5b18100209,0x462600ed0400414ed8,0x44e600ec044ee00ed0,0x790400ed04008bcec0,0x8fc400c1da006c48f1,0xb95f38006b9de00514,0x28edf4005184b4006,0x3b1003b6b001476fa0,0x50d899a62a00519b,0xd115c400edc40111d2,0xdc4006c4cdc462a00c,0xd0028514cd1d30028c,0xe001ae292d3c50028e,0x1751476800d71476c,0x15e78e008f45300478,0xe440]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 109 988 [0x1207085208ca4aa97d,0x2823e021401fc92ab1,0xcb670b11985623e81f,0xfe846a046907fc7d24,0xc2250acae11f810e8b,0x117472bc787f44ae95,0x823f8ccb6adb2b1f8f,0x988b216b4ed86bc1fd,0x1fc66e11682d2842a1,0xcc3fc1ccc58856331,0x4085756d95295f4240,0xfa090415b474c22682,0xff812082b284801987,0x4eb61a2ae83ff36ca0,0x409001534e116466e5,0x93a66e2a2842c1988b,0xa88004be95]) (by decide+kernel)
def stopd7_54:=stops 40 [0x3be17a0077d6f400ef,0xce778029f2bfd0029f,0x43caf0062257fa001,0xcc04015e1b30801de0,0x60ee303005791b802b,0xaf0060cccee4d300,0xb095e16200c1ce4f2,0x62f5001df500103ac0,0xbc3b6a003bcc5c015e,0x5798c80dc77876802,0xc2c015e31600af3190,0xcae009aa57152802b8,0x6c8c2bcf24015c0135,0xa58218768a5821877a,0xf15f18578a58a18768,0xc4b53601877b44c30e,0x4ad0024c310d0498c0,0x15f0430ed049880c]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 78 586 [0x20c96c4e66d72b85ab,0x6c210b806eb085a031,0xb9a6a10880f1434311,0x467694bdcfb81d99,0xffecffceca422e04e1,0x481c9fbddab46c2010,0x4a1a4875c610bc7383,0xd5fff7431788ba0908,0x395b3ac24302c4852d,0x90e]) (by decide+kernel)
def stopd7_55:=stops 40 [0x49b00c4b5a024c312d,0x9880c4a63024c310d0,0xf48c2be9024c310d04,0x9f5130c33e12618778,0x1291850430ed4db861,0x2bc24c10c3a5902203,0x430ef22d18578678c,0x1430ed0b50430ed0b5,0xc474615e3fe30af0b5,0x92dc030b1ded06163b,0x2b4008616434118185,0xb447410c3b41101859,0x416018592d68086164,0x1101859298c0861643,0xe38a30afa408616434,0xc67d41858cf8430b1d,0x1633c53461633f70c2,0xc3b463461633c2c46,0xc4a469c10c3b45441,0x5608]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 98 1160 [0x85540b8ac812166aae,0x3da86d6eef7d836009,0x8013a44f526ed5da17,0x9cb6d64f16afbac020,0xb6ab9d61b5b278bf82,0xcafd2ad9d65642cbde,0x6aec61164d6b64ab89,0x40120b5aa61f9a9c43,0xb9ed43677bec1b17cd,0x4ea449b8e]) (by decide+kernel)
def stopd7_56:=stops 40 [0x78408c2bd202143129,0x1876ce0430e9105185,0x20861db0810c3a4156,0x29461da088c461d21b,0x6e1876a00440625208,0xf410c3a411198c3b41,0x2480c4a453410c3b47,0x5c10c3945e4615e082,0x408c3b52080823b49,0x6d9da9010c0db4b41,0x21876a404406252086,0xc3b4106990189493a8,0xc33423c10c33423c10,0xed680880c48411308,0xed0421a30ed2cd043,0x461dace208ad2cf043,0x1896c6044062520839,0x3b410828c3b6302105,0x4a4f2c10c3b4113b8c,0x86a461da0842480c]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 92 857 [0xa2d59895fbab9ca9a5,0x381624306faadac934,0x4a676b632b773aa612,0x24a0e278b31ac631d3,0x525b2a24a8e125072a,0x1beaa634aadff9849,0x1a516adc4f12407091,0x32b7088218cd648914,0x9531a572ae1248122c,0x4d534e]) (by decide+kernel)
def stopd7_57:=stops 40 [0x1790430ed0463630ed,0xcdac2861da305148f,0xed1430514cd1d3143,0xc615e78e308f175143,0x7279185791b8c2bc43,0x1d62c230af0b13030e,0x2c615e1da30afa8406,0x8eb9018759e68c2bc6,0x97b0814a3e6702947c,0x4a374f3c1103e41339,0xd47f680a5104c423c1,0x7f682965bc21cd2ed9,0xd822f5a0a5823d536c,0x3a087ac9d043d64fa6,0xb204f8f59827c7ac51,0x24c41191850498dd1e,0x67a627c24c12636590,0x2be66a5f8]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 70 1171 [0x4d7be6c729cccc42d5,0x27e63a63a6b39999d0,0x1acf73393fdbcecf7b,0x65358df4c64debef3b,0x4e3eefbbff75adf4cb,0xe125c1258b03125826,0x3a24c04e9931258a6,0xb7126]) (by decide+kernel)
def stopd7_58:=stops 40 [0x72e3fa60812fccd47f,0xc7e821e92f5308293e,0x931bb081263e41564,0x9882320930529ba1b2,0x23353f4126dc6ea004,0xf0440f90466a5e8af8,0x930409fa091f4bd15,0xd3a9045ea404988272,0x5a024c413108f0498d,0x7e823972f4b3412637,0x6e967824c6e8210d4c,0x8c824c1ca6ec604cee,0x8c093082a3b1812620,0xc7a5374bf0498414dd,0xdd313e9843cbf4dd1f,0x7ea26206da616127c8,0x591918b4c4f876a62,0x9627c24c1163659022,0x67]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 78 1157 [0xca9f6f6e03f0af4f7b,0x9d614591bf4f9feb55,0x578f92bddba3ee145d,0xb4fa7b95dc4d5e9ff7,0x33d692b953dc5f7575,0xb85174f2b2bbac2e3b,0x77dd56b5bdbdbf5afb,0x2647b126426293b4ff,1]) (by decide+kernel)
def stopd7_59:=stops 40 [0xdf0a76857b26cd0df,0x537c7f0a7c057b26d8,0x3a12608c1f2ca1023e,0xd853823076b26c08c2,0x614e0881d6c9b02208,0x4808f94e11fc33c117,0x568f90a74808ed093,0x441310a70568ed093,0xa02475a049823e5934,0x23b593404b91d64d9,0x6047424c1603e429da,0x3b5902c0b91d64d81,0x92f46141103e429c16,0xf045e8c2b6046e8267,0x938cb90466e40f94d,0x81105c8cb26c088232,0x440e96414e088252c,0x47cb2044071d290a7,0xce90a70930474b20cf,0x1260871]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 132 1178 [0xb3fcbadc4c5d95b93f,0x8bd4e9049c741ab2d,0x83a76ec020f26f6f71,0x8b656eb0bd6f5d601f,0xa4e5b6b9115ef5b96,0x27071387548d26e1bb,0x204e861564f10a04d0,0x7bb85b013a104993c0,0x3dfae6e7fab7bc84a9,0xf9cd87c89edd7dd01b,0xb7e9563bea013bebe4,0x87d434f3e6016083c5,0x74269326e40f327cc9,0x24c510931]) (by decide+kernel)
def stopd7_60:=stops 40 [0xc24c11f273612608f9,0x6093046c867822e433,0xf4e1045e849825c6cb,0xec7f0a78457b26d08d,0xe14e19e57867982dd9,0x89f6c19e4f8678e395,0x24a5f8928ff97619eb,0xbb125845db3f8fecfa,0xa85a88e823f47fc8b4,0xf441163f5a05a822c9,0x885a9635c110c963f4,0xfed02d4b76812c4f85,0x90c8fe16a4325f9e88,0xfd3d1045eb40b5047a,0x374110c97a16a08864,0x46469c116374544116,0x1fc474b44bf0560816,0x1518fe10258bf2d1]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 112 1191 [0xe39620ff7289933dce,0xf154404e0e40f07c26,0x510bde43a9a04e84f5,0x9ee42229300bd7bc04,0x754276ef820ce83f0d,0xbf667bdc0274427502,0x2736e8fabb9d483f7f,0xaeea59bb7381d2af1f,0x4fcf1fbc7eedd3fcee,0x7ee778fba1d5eedcae,0xd5c9f9a3f78ff2f4ee,0xb87ceef7ef57265224,0xfda83fef01f8f7a]) (by decide+kernel)
def stopd7_61:=stops 40 [0x8f90558b1fa08714bd,0x2c8c820a52c6ec2045,0x458dd05b8b1ba80110,0xc4f8208920591914d0,0x5939045a258fd1792,0xbd11d045a27e88e822,0x117a23a0881f208b44,0x4823f41104e53e5a0c,0x258fd8c9011647521d,0x164c52022059390410,0x8cbd0454658fd68088,0x94b1ba08434b1fa08a,0x52c6ec60440b232083,0x2c8c9e5822c6e8210,0x637410d49637410849,0x72fc5e4116374118d9,0x887962fd39c7f1c54e,0xd72792c4f8cac22c6f,0xb1b62c2589f0b13058,0xa840]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 132 1093 [0xd3d5c48d085d790a57,0x9d848e085ab733d5d6,0xabd2ec62c57b570fba,0x747c3fcd2e57d1a9ff,0x1e153e6f92a155eee9,0xdcae1f9bdaae1f8f89,0xdcafd748ba78b3be55,0x2c49009caabc3ba9e4,0x570f8922153af294ae,0x6b90fb849716d3f95a,0xa5d8c58aaee12482d2,0xc70a76d2bd3cabd357,0x96ab7bfada57753124,0x7419db2bbbdee0fbdf,0x1fb3ac1f06]) (by decide+kernel)
def stopd7_62:=stops 40 [0x3e1da589f0eda858df,0x2c6d9e69627c62cb1,0xd02f4af685045e8eb9,0xac105e983b42f7015e,0xb52020bd3b4105e903,0xb5a020bd3b4105eda3,0xbc105e903a4105ee03,0x11e997a9d23fc20bd2,0x2f520d397b081583e4,0x440f9049d25e8d3da,0x36cdd1a704b8dd1a7,0xb0413108f0560dd056,0x7cd123f826872f5a02,0x21494a422f2f920c49,0x74a42cc10a3a520598,0xf89011139f89010a18,0xf8802cc11da9010529,0x7e90111a9f89010a99,0x598409]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 74 1195 [0xb1375a7fb809d1edd6,0x5939aec76eb1dbd90b,0x88360093e641b11377,0x55bd96893176b1055d,0x3c9f4f8f8055758988,0xc2e9f634b2d3f75499,0x62ace217f77bf7713e,0x4ff]) (by decide+kernel)
def stopd7_63:=stops 40 [0xf0811872bc2cc204af,0xbf0810db2fc9ec204b,0xb33b4205717ed8204,0xd63fa40b320f3ad824,0x40ad2fc10528699f89,0x17f802b4bf6812a5fb,0x442e7cb610527c2570,0xc2aa7ece042ea7cce0,0xc5a67682ac2aa7682a,0xc7ae7e82ac7aa7e82a,0xab2e3f5b02ac7e82a,0x8119c9f30811ec9f2,0x812779f3093b411f3,0x5ec204b8f96d0811f3,0x8bd0d96c08dd047b6,0x54c1fa08c0569fa7ba,0xc4117a27208c1f2082,0xa79822f41113903e53,0x4f50414a76]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 104 1199 [0xedefb7db72a4f74ba5,0x52ab8980619dfdded9,0x283abb726957efa557,0xa9c6f97becee83a9d4,0x74932fbeadcabbdf53,0x5a745ada45adeb32b1,0x81637c8d637cc05816,0xc8598c45590b358c05,0xb482ac9c2eb69ffd6c,0xcaec4ed607add20f24,1]) (by decide+kernel)
def stopd7_64:=stops 40 [0x829481f208be4294ed,0x829571bad810529ba0,0x1105c8ca06c0882320,0xe821ed2f5012d97a80,0x69ba0b72e375b02dc6,0x297280104a9ba80105,0x4822f410a9903e4115,0x2015a7d82235207c9e,0xfe9ee3f82095207d82,0xe5713e2f27be5fa7c8,0x8fe67608bf3a11fc5,0xb1fccf4117e7463f9f,0xf5227e97a7c608bb4f,0x624fc481a640f94fd1,0x608ed4808394fc4808,0x8bcfc48089ccfc8c16,0x11da0842436cdd4808,0x7b821873b43dc2cc]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 127 403 [0x4b603fc93cc9d9c56,0x6c7586ca13d59dc4b7,0xe012dc7a1b304f3b89,0x6e3dcc25c825b0f712,0x6595f512e8713a5e89,0x612f43b89760978097,0x4469598ee25e025f0,0x4be04b9111a12f412e,0x130012fc1445d04ae0,0x897052ab3d5edcc993,0x86e8fd3dc25c9b5567,0x6c7f974374dad8ff2e,0x972bc9dbad2f98ee6d,0xfddefddc4fb0ba7c7f,0x770a2d5c9fcb84ae05,0xfbb89e2feee549f65]) (by decide+kernel)
def stopd7_65:=stops 40 [0x6608204fd3b94808ed,0x11873b42cc10409da1,0x6cfd27b041027e8208,0x1fad810409fa082043,0x2729011079f2082057,0x948482cced48166088,0x16608ed481660883d2,0x104a42cc106d9da30a,0x9da1660881d2902cc1,0x821870db3b461410c3,0x93d823752022030e94,0x23e5213d82209c8c2,0xdb375a2d2023b4e6d2,0xf5202201b69c824ff0,0x66e82201b67cb46822,0x3948d1e08ed0413e1b,0xd480882e4e5b240441,0x8ed26c90123a9096cb,0x22f5a44117b492025c,0xd2608bd1c9485ea758,0x4e52023e4123a97a]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 138 1217 [0x4a4fbbfaabeeaca776,0xfbb89abd3d6b953697,0x4a76ce4fbbdb67524e,0x261da21b389e461fb9,0x9e5f773da5c5d64fb1,0xddab9594024aa41b38,0xeb395dd4cac0156c44,0xb8eec4f17ef4f530d2,0xee7084824c03f7fbf5,0x2f80fcdab817c1dfe,0x2759df726aee691a11,0x6df771d87d3c7993b9,0xfddce1093d6ab71d1,0x1d01b2d0]) (by decide+kernel)
def stopd7_66:=stops 40 [0x20881f24ea09a54fd,0xdb0237410728699f8a,0x7046e847820e537423,0x26d17ad3208bd08f69,0xd01104c44e415a3e47,0x269b2f5a0220b9316c,0x40415a7e966b6046e8,0x96808254fd69d045eb,0x8434e7cfd6827208f,0xd69f3b410869cf9da,0xa8cfd0421ad427e821,0x71fad810869fa08435,0xb02374135297a08435,0xc015a7eb53822f4b3d,0xc82c07c82095c07e82,0x8ca0608fd04d525689,0x1220a7ec6043124139,0x862481f2a0608bd043,0x839482731811ce9da0,0x410729dad5608bd8c0,0x1ab]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 101 1228 [0xa68f98d75c4aec6276,0x7c55272f8aa4e14d67,0x2805572d10aae262d9,0x495bacabad2e8bd1ac,0xd6d22d6f59958ba499,0xac9c2eb65bb6ce2162,0x6caee9f8907925a7e2,0x571130fba9eea7f261,0x76261f569f4813e53c,0xe5]) (by decide+kernel)
def stopd7_67:=stops 40 [0x839481f208e74394ed,0x839571bad810729ba0,0x1105c8cc66c0882320,0x3022a73f6312d97b18,0x115397b19b02105476,0x1082ae375b02105374,0x3020953763020ad374,0x2776af3b6309c82366,0xe640f9044eed627682,0x88bc81f2d6608bd044,0x41103e44e410849b20,0x41103e41100ad3e48e,0x223b207c825052e472,0x9f82207c82095207c8,0x17a9ee08bd04d6a5e9,0x415a6e826b92f5adc1,0x4a0e5cd20412a6ed20,0x5e411ef9fa9f208bd0,0xe8bc825c6e823df2f4,0x3a1045]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 117 1228 [0x4d403fc93cc9d9c56,0x6a1d6b0d13d59dc4d5,0x35813547ab0513cee2,0x3e6e44d704d4144551,0x26c02c4d323ef44d50,0x9b409b2595c945cae,0x6d026e06136c3b89b2,0xc13581fd5ad6798ee2,0x84dc04d707f5acf136,0x3377dc5247f35be3fd,0x91374e64c55757e6e7,0xdeba6d53089ac153cf,0x4ca89ae173e44de2dc,0x85c7e9ee078baad16f,0x26e84f71ac2b]) (by decide+kernel)
def stopd7_68:=stops 40 [0x13f4135d97a67608bd,0x8bd047c25e8e4823e,0x824fb2f4cf4117a746,0x23c8ac5148f3e3045c,0xd2bc9f45148f1d327d,0x514768aa8a3076ce20,0xb1466d6145a676d615,0x99a45628514cd1d322,0x8a27d14533474c513e,0xbd1751476ce20d1476,0xcec517a41a2ea28ed6,0x4af8421e5d99e8a2f4,0x910f2feb1f297d0855,0x8ca88797f58cccbe0d,0x2bc55443cbf111ac5b,0xf2fc43cb4caf15510f,0xf2dc43cf5cbf3d510,0x43d717ed843cbf1111,0x18561553b4]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 78 1246 [0xee33898aeeb9b8ff2e,0x301603bae6e3fcb889,0xba37566a74b9bc0a3b,0x5d1a41d99aead75d06,0x95ce9775d979965a7b,0x767baccf72bfbcdfb7,0xdb6e67cf8377bf6079,0xbab5ef1ec6f817c33d,22]) (by decide+kernel)
def stopd7_69:=stops 40 [0x6b0aa9cf58555afced,0x97616358b76c31fdb0,0x37845dc23e52fe11f3,0x2be128497708cccbf2,0x8254bf8415a5fc246f,0x3f93cae27db11b93f0,0xb638fe1626171aed8a,0xfe8e63fa388fed923f,0x23fb678fed9a3fb658,0x6b8fedaa3fb698feda,0xa5206fb6d8fedb23fb,0x62c25d852905c6fb60,0x6c2c24f8768b096e31,0xb61db5081e62c2b89f,0x5a6fd420b8db6d5081,0x20095206fa0201]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 87 1201 [0x9db1db3bdf7bba0fdf,0x31be0e9f4b3dd36e87,0x99ee2b595c967ff94e,0x76c76924b6bdd9eea4,0xec0f6b17becf2f7d9e,0xf7127e4032877b3bff,0x380137c7bfbd3f7593,0xe2708f7fba3ecf7b71,0xc215226f8abdc4e21e,0x9c4109c009]) (by decide+kernel)
def stopd7_70:=stops 40 [0x92f942ea16ea1750bf,0xd2fc3b4fa4bf25f3e,0x27d4347f6dda857d45,0x543cbe25f5c4fb625f,0xfa8dbe57a50d42fcaf,0x1d2f43b5713ed83b49,0xf502b49fa85aa5dd42,0x8af1ed5112faa04a93,0xf6c3da4f9cc8fedc3b,0x692f9b8f715e3dab89,0x62d713ed862c9f5132,0x47f095dc4fee0ad27c,0xeb1fdba47f6e71fdb9,0xdbb47f1dd1dc7747f6,0xf11fc5342549f6ef1f,0x1bcc7f6]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 97 1251 [0x9f1d5feec09f1ccf97,0xedccf9b01f8715bac0,0xfedfbe93bbdd21fc7e,0xa5eb3eedc01b27f6e9,0x4da9076e9f9bef4fc9,0x2815a2058221a60569,0xdd645d6ba4e30a8402,0x17b9db757137dee9fb,0xf7b727b97bc02e7b55,0x80180ab8818208642,0x48a98dac6b73eaa206,0xfffb288e]) (by decide+kernel)
def stopd7_71:=stops 6 [0xb89f6f51fc2c42549f,0xedee3f8c684a93ea2a,0x37c8f]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 5 314 [0xb59eda5f]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0 ++ stopd7_1) ++ (stopd7_2 ++ stopd7_3)) ++ ((stopd7_4 ++ stopd7_5) ++ (stopd7_6 ++ (stopd7_7 ++ stopd7_8)))) ++ (((stopd7_9 ++ stopd7_10) ++ (stopd7_11 ++ stopd7_12)) ++ ((stopd7_13 ++ stopd7_14) ++ (stopd7_15 ++ (stopd7_16 ++ stopd7_17))))) ++ ((((stopd7_18 ++ stopd7_19) ++ (stopd7_20 ++ stopd7_21)) ++ ((stopd7_22 ++ stopd7_23) ++ (stopd7_24 ++ (stopd7_25 ++ stopd7_26)))) ++ (((stopd7_27 ++ stopd7_28) ++ (stopd7_29 ++ stopd7_30)) ++ ((stopd7_31 ++ stopd7_32) ++ (stopd7_33 ++ (stopd7_34 ++ stopd7_35)))))) ++ (((((stopd7_36 ++ stopd7_37) ++ (stopd7_38 ++ stopd7_39)) ++ ((stopd7_40 ++ stopd7_41) ++ (stopd7_42 ++ (stopd7_43 ++ stopd7_44)))) ++ (((stopd7_45 ++ stopd7_46) ++ (stopd7_47 ++ stopd7_48)) ++ ((stopd7_49 ++ stopd7_50) ++ (stopd7_51 ++ (stopd7_52 ++ stopd7_53))))) ++ ((((stopd7_54 ++ stopd7_55) ++ (stopd7_56 ++ stopd7_57)) ++ ((stopd7_58 ++ stopd7_59) ++ (stopd7_60 ++ (stopd7_61 ++ stopd7_62)))) ++ (((stopd7_63 ++ stopd7_64) ++ (stopd7_65 ++ stopd7_66)) ++ ((stopd7_67 ++ stopd7_68) ++ (stopd7_69 ++ (stopd7_70 ++ stopd7_71)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_0 stopl7_1) (LevelN_append stopl7_2 stopl7_3)) (LevelN_append (LevelN_append stopl7_4 stopl7_5) (LevelN_append stopl7_6 (LevelN_append stopl7_7 stopl7_8)))) (LevelN_append (LevelN_append (LevelN_append stopl7_9 stopl7_10) (LevelN_append stopl7_11 stopl7_12)) (LevelN_append (LevelN_append stopl7_13 stopl7_14) (LevelN_append stopl7_15 (LevelN_append stopl7_16 stopl7_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_18 stopl7_19) (LevelN_append stopl7_20 stopl7_21)) (LevelN_append (LevelN_append stopl7_22 stopl7_23) (LevelN_append stopl7_24 (LevelN_append stopl7_25 stopl7_26)))) (LevelN_append (LevelN_append (LevelN_append stopl7_27 stopl7_28) (LevelN_append stopl7_29 stopl7_30)) (LevelN_append (LevelN_append stopl7_31 stopl7_32) (LevelN_append stopl7_33 (LevelN_append stopl7_34 stopl7_35)))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_36 stopl7_37) (LevelN_append stopl7_38 stopl7_39)) (LevelN_append (LevelN_append stopl7_40 stopl7_41) (LevelN_append stopl7_42 (LevelN_append stopl7_43 stopl7_44)))) (LevelN_append (LevelN_append (LevelN_append stopl7_45 stopl7_46) (LevelN_append stopl7_47 stopl7_48)) (LevelN_append (LevelN_append stopl7_49 stopl7_50) (LevelN_append stopl7_51 (LevelN_append stopl7_52 stopl7_53))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl7_54 stopl7_55) (LevelN_append stopl7_56 stopl7_57)) (LevelN_append (LevelN_append stopl7_58 stopl7_59) (LevelN_append stopl7_60 (LevelN_append stopl7_61 stopl7_62)))) (LevelN_append (LevelN_append (LevelN_append stopl7_63 stopl7_64) (LevelN_append stopl7_65 stopl7_66)) (LevelN_append (LevelN_append stopl7_67 stopl7_68) (LevelN_append stopl7_69 (LevelN_append stopl7_70 stopl7_71)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2846=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 314 314 2846 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2846) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x2f88caa2f441c214bd,0xda2f495c7700a8af58,0x325ea3b8fedf63f88c,0xc008c95e10464bf882,0x64bf042325c88c8c2b,0x8b1802bc58c417f484,0xc17ec858cbf1631857,0xc61325f8b18a2f458e,0x947b3a51fc58f517e2,0xaf1ef085f8a36b2f4e,0x7822f47bc615e3de00,0xf1fdbf47f1ef205f8f,0x214bd21b1f5c047f6f,0x216017f1021481fbc8,0x2000853b80042883b8,0x2042d83f8]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 155 314 [0xb45c9b7469700ebc85,0xafe58c59f4b00cba93,0xebf93153e0717910f3,0x7dccecb9287a357f26,0x79236acc842cd7e819,0x1959264deb17260088,0x1b332cf8dd056cdfa0,0xacc01bb83b2aebb221,0x64b9165d1ea207275b,0x8076d927b300718079,0x2e45973a474dc87edc,0x6271289389ac9725e1,0xe0093d9bb43c580483,0x2560257d138cac9b83,0x4d967c6c82565b]) (by decide+kernel)
def stopd8_1:=stops 40 [0xdc70214bf0810a28fd,0xda0800429dac800429,0xda0021481de0021451,0x7a10a2861da0821461,0x14bd7030852f520429,0x2c4214bf7051fc4842,0x42fdc1c7f18d0852fc,0x7f1001a3b8a442dca4,0xfa442fe20c997a6bf1,0x41dd100083fa2642b,0xaf11f8bfe420bb880,0x22003f8407097e3e22,0xe848808fd091001dc1,0x784fc5b84e45fc4745,0x2217e10384bf083e25,0x141dda2217efa215e7,0x880]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 292 339 [0xc244e30f4767a50f7b,0x904c46c21e0938cbcf,0x4e8a2978ca928b3e72,0x989c49da177041cee8,0xda2d7641cb1f9e7c8e,0x61f13d5aec96548c89,0x60f8026107c72cfc42,0x6dcfc99ba778e0e693,0xfaffccec96d2c727b9,0xfc6c8e8a273246b073,0x3aff358d9125b4abfc,0xddd36845106438e774,0x76d9336f78e0fd7cfb,0x53bd7f843013b61a75,0xed8065fe3af75e9f67,0x36b75caef690bcd87c,0x4128db138d17ad65ef,0x88924228baa2345e5e,0x2da6f3650f85d622f2,0x21271f6a549854e227,0x3dac2562e5b66646f3,0xdb266c1cb5a0621bbe,0x9ef5ed4a93b6f18d4e,0x879b0958f8ead763dd,0x45f998feeeb4efebbb,0x7f8d96978ec917bbb0,0xf7b4bcbac82c1b09df,0x4024938841f1e9e6c2,0x2073516a20b06eba96,0x46e8df087ad9c7]) (by decide+kernel)
def stopd8_2:=stops 40 [0x3c5ef2505fc404a0fd,0x885fc40c5dc40c5fc4,0x2fe202007e8e885b8e,0xb100103fc07e2ff900,0xa8de003d4af8800f1d,0x2000c77843c4007587,0xe71d1001df100063ae,0x76c400146738e8800,0xbc07e2bf9002be2020,0xf11be2002077800e12,0x857f21857c40430ed0,0xc42030ef181c257fe1,0x7e2ff94a2fe202947e,0x21ab3f62020d33f65,0x25e8f8822b417e2f62,0x440440f9041c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 435 393 [0x5547921083e39db8b9,0xcf2da6dd733e75d92d,0x76bb25b6eb3d0aa25a,0xb3b993ba8d48ab5d52,0xa7551157c885ce157c,0x1c82e80b367a0ea6ed,0x2a4ddb37aa88b48bdf,0x1b0e3f22d24215529a,0x950eaae29fb78c05d2,0xd02e333d9da41f381e,0x55c5bc522ad4b68866,0xb9e591a9256a0d6e53,0x4d630624a91a6b349e,0x38fe72f326992ead4c,0x1b6848473f2711cfe4,0xdd8d911cfcb69b1632,0x27b172835a127b1d0a,0xc46be8cb8a855a1271,0xf4459ba9b363e15169,0x6560bb439ff879c944,0x5cf2e7f28daf8c3898,0x7e823cfad23659f912,0xc6d43cfc05de13d1b6,0xb5cca31635225ecff9,0x2e542a9c7967f48d9b,0x92479f5c796d10ca86,0x2c551af0908938968b,0xfe770cb222a8d7abc7,0xd9714c18f1ad1c7d38,0x82e07636d30f9dcf90,0xca5af99d900939f905,0x6d58b10f3ead72f933,0xd64ce4365aaace4f54,0x76b1b35c6f33adf3ea,0x42e54e2ae7d5ae5f26,0x9432fcbec1d7d2f918,0x120a84c3010662276,0xb55a7dcee6766ee716,0xb39d9df22fdcee7bba,0x45a64f5dae171f9bbc,0x9169b8752516f1e67c,0x9d1e68e769dd4b4f1f,0xaff71699249dd4a2bd,0xc5fbd315c24a33a3d6,0x8b88f38e2eb4922b54,0xebfcd83ea2d39c2a92,0x3ea2d72012798876]) (by decide+kernel)
def stopd8_3:=stops 40 [0x8bfe568bf88083acfd,0xfe43e65f8888fe223c,0x4e165ff27092fc7cc7,0x997fc83acbfe440bbe,0x7e4b23f92cfe2fff0f,0xdfc5fb87fe2fff3869,0xf4807097e3e240af12,0xb56217ee223fc421d2,0xaf082625f898aa2f4,0xf7131fc4c4615e2620,0x240bb25d1fc4c4974b,0x78d1802bc68c417e26,0x897e34608bd1a3185,0x8d192e97e4223f8d19,0x615e3ea00af1f5085f,0xfa822f47d4]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 296 462 [0x4c52d4cb6cf4da972e,0xf8ee72d67ebe6c9c7d,0x82539ecbee44f4cea3,0x5f7a0a7e522ee20f8e,0xfb9994fc429ad63a69,0xfcfd2f77243564d289,0x97104b5f07c710ebf8,0xa45dc5d60fa9549f99,0xfa955afe3d83f414fc,0xc7733dd7a4f76acf60,0x4c4e2ea2e206a9ebfe,0xee2167d7f1c3ea5548,0x1cc42dd0fa955cf87d,0x98871f9fa53f4de9ef,0xc4e2ea38e0f6c710b8,0x44b9910e3aa946fc84,0x57722bdaa946fe3aa9,0x9b5ff1aeddd79f2777,0x1251a515af29741f70,0x6da9aeb201e6eb05d0,0x35e98886a5a29d9a9e,0x59e7ce7640f7787913,0x40a879a6e7a9ab5d08,0x5afc3c1f5f87a5942d,0xf0fd7e1e4140d83e76,0x4d675e1e0c426170eb,0xc0496ddce49e508656,0x86e024b6ed485b348d,0x77d0a2130f20d9f386,0x7bec13be8df6418a76,0x9db0533a00905030fb,0xec1a53f070f5929ecd,0x4c852601db648987e1,1]) (by decide+kernel)
def stopd8_4:=stops 40 [0xb2f486d517a3ea40bf,0x5d9ba20e1765eda0b,0x903f4245505d9bab15,0x1767705dc02fd505d,0x41767e840017677001,0x4002eced381765f840,0x417630ed0017640ef0,0x8082ecfd0bb2030ef0,0xe082ec81f2902ecbd4,0x780b45780b45f8478b,0xfda2c5fa6b45fda185,0x1e20e57da5c5fb6b45,0xf5820e4f87488395e3,0xe5f883882ec24441c9,0x41c615e20e00af0820,0x51fcdec7f10727f2f4,0x7dc417e0841cb971]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 196 485 [0x49d78c46b3afe20f83,0xb084de271209489374,0xcaedecdb3c1c94499a,0x2a8d44a22f640361af,0x82565b5f688e7a6543,0x7d8ec43cd99f1b5228,0x48865b0e7e01271078,0x9c024a3630938aff45,0x27c8048c4944c4ad05,0x2603b55d7f987fb93b,0xcde58eaeb008866f9,0xf95272d54cf5f74ccf,0x5978d662895cb40ca6,0x7bb4f2b7f77f013789,0x7dd5a6f7986eabad2b,0x19ae4cc355d31d666d,0x5af726c7c999aae41d,0x6e553a50a89c4b41da,0x198aa340221682aef2,0xe59907cab503989429,0xab41c980443cf26245,43]) (by decide+kernel)
def stopd8_5:=stops 40 [0xc2bc7dc015e107dcb7,0x7c5647f1f7145e8fb8,0x4197e6820cbf0f91,0xcbf0831857800832bc,0xa0832f420cb17e9820,0xfc20f517e1321065f8,0x63caf0835c5fb60832,0x18f0912bd60c791eb0,0xc63d50a3b463c2448f,0xa48f581d257ac0e927,0xaa147684887491eb03,0xe103a4af0e91057874,0x1456820e92b5907495,0xc3a7515e1d240af0e9,0xa8bf581224fd20e92b,0xc5430cf5801519e23e,0x162a146ea]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 210 512 [0x97e41ccc806510f25e,0x9be97a49e55ba234de,0xcaed1dbab6d8ee30bc,0xb15133bbdd32e950c8,0x3a52572d430194df2a,0x59f37895d8df384db1,0xdceadf0d3cadfddfd8,0xe5d0276ef84957b38a,0x972b2d30e316dfa9b1,0x3ab4def34b90befe66,0xa36abd2e623bcdd343,0x9d992bb52f9e4de577,0x7a88ef2bd51b900907,0x7bdfcb34dcfa5d7ba3,0xfee6760120eb2e52f9,0xd2f1d9722ecfa3f7a0,0xdef277cd1def7ecb5b,0xdef49109debcfcdbf9,0x1b0b83562e4a5f937a,0xb3efcc52cbf11802e,0xa701c]) (by decide+kernel)
def stopd8_6:=stops 40 [0xbf5820bf5823ea8df,0x89f5830af5800af581,0xbf5808bd59609f589,0x4f88f8feb02649f584,0x7d63627c72c7f5813e,0x7d60427d60827d61a2,0x3d60023d60027d6282,0xac0a527d64a27d60c2,0xac204fac144eac044e,0x593eb047c9f5825a4f,0x5863e4fac1cb27d607,0x7d657803eb2bdc5c7f,0x12201519ea8eacbf18,0x4551d59be122a8619e,0x489a27c24550a3742]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 324 535 [0x5fe304400436136f56,0xf8225022421fbc2232,0x42a3a1ffbec1131d7c,0x1412844e0448044679,0x3a608ac08a808a43a1,0x8bc08b89708b408b0,0x46275d3c230022539,0x408d05e68e84660464,0x84600456044e72e08d,0xf55846c37154e11a82,0x4620450046e07e99bc,0x7211c0dc51de58fa70,0xc50a119011601149eb,0xdd211b811d011c80ed,0xe7423b36db8a15ee,0x47a03846e0be77211e,0x66045a6d845473b748,0x652608d808f8372284,0xb9090008fcf047c047,0xb90908975be09046e2,0x24501c2440243295e6,0x9cf9d6a5a66e282460,0x50a124811281240123,0xcf73b6dcd58c125091,0x7824d01c24c179a092,0xa0049e3715c8bc849c,0x48e048a04a404a204,0x254179aa4c1298bcd,0x960095c09586728255,0x241025b25096809640,0x4b8049c0490048c78,0xcd04c004be04bc04ba,0xc304c404c27999b94b,0x329e3729b9a0990098,0xe5c13381330bcd78c1,0x81308ac25c02531b8a,0x284d004ce0a1180132,0xc131012e81248dc572,0x780f84d21bc0fb6e14,0x7cf58cdcd73608c409,0x8076e28508c8098c09,0xb0176e909a409ac09a,0x84d20be71b915b9a09,0x900980773b7484da03,0xa4c13401370608cc09,0xe84de7229d09b809b0,0xa5d79a304e04be3728,0x47a53728271021f1ed,0xcde843e5a5ccbcd04e,0xa9c84e804e6043810a,19]) (by decide+kernel)
def stopd8_7:=stops 40 [0x827c204893e122209f,0x122308f0910047848a,0x4f8488a274104893a,0xee28a8b728a8bf0912,0x645457f4545f8034a8,0x1fc0042a3b8008547f,0x6547f0400a8ee08015,0x5e71517e1150a3f422,0xa941dda1517ef951,0x1ca8bf0ca8bb0ca8bf,0x54578200a8fd1ca8b7,0x600151da1e200af0f1,0x7843805475803ca8ed,0x51de0032a3ac006547,0xa354738e00a8e71c01,0x15163b99005477000,0]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 318 630 [0xbacb9fb2f18a5b775e,0x46d432dc0a2f37f52c,0xdb8552cd940261f20,0x69d310987931aafbff,0xa46f7c9bc480482c1e,0x371a8c5617f1675dd6,0x9c7a2b0bf8b3aeebd2,0x98848381811f7189a8,0x13d33add27f17ab41c,0x89e96ebdec4d2dfc7d,0xec70476909444d325e,0x9c51551a216b67a125,0xd0cd2ab77831d73118,0xc18e58fd22688ea94b,0xaaf135aa6d89cc9128,0xdefb4dd3f547d4d89c,0xb5d10978c68f28939a,0x1262c74c78c49cdec7,0xe2459d7d75cc8a012d,0x1465f004a145e83cb2,0x760c5e9a0ba8d68b46,0xdd8a5c18b245541945,0x45154a68317b69eeec,0x232cdeae297022cbdb,0xa8e3ce3e6442616650,0x92898894a469ace5ac,0x65cb892b45656a69ac,0x5c65b08dbdd88ac4dc,0xe54495a916a826e32e,0xc98d8aca90c8b45632,0xad484ada23519169d2,0x8add88dc646a972624,0xe2b19319495a7b9096,0xb8cb2e44495a2b6a02,0x8dc65c88c065711589,0x94b2628b0a34eb8a5f,0x3a4b73f]) (by decide+kernel)
def stopd8_8:=stops 40 [0x3bc02a14768200a8ed,0x50c3b43d5515e01510,0x8294a8fd542861da09,0x51fa296a8bf1cd545f,0x2547ea65440ff0499,0xbf125545f853aa2bd9,0x58ff04a8b1fa16aa8,0x82b0a8fd0bd5457aa2,0x17a0952e3f5b02547e,0xe162a8bf71b1fdc655,0x1aa8bf71d1fc67d517,0xc7f21f545fb8f8fe3,0x596e505acbf7211fd2,0x68ee16b1232dca0b,0xcd06a97e68becbf16b,0xcee283065b941832f,0x686]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 229 668 [0xeb127ea41ae736a8a5,0x815081548ad0c49811,0x35aca15381520d6151,0x74bc14117f1236b6c8,0x897d1e91366829f3c6,0xad547d44cceb285505,0xc62a93d514d6b29e74,0x3d175167ce7e236ee3,0x5e9ef7ba36fe95bc55,0xf6c8d3e6c5753db167,0xba9fae24cd87e9dbad,0x9585541d705480b15e,0x15edbce0aa8962b3af,0xec5675d5dee37a0a94,0x54e2b8af55e9b82a63,0x401f266d6fa14a7038,0xc15594f447cceaae15,0x4985562bcf17ae169d,0x9958af4eb3cd10ab05,0xe7488a73d855a47b42,0x81f930a0f9224c4d40,0xce83db90ab8358589a,0xb029855e182ac3047a,0x7c2b21e2a0ac47fa82,0xa0ad4070ad0c70acce,0x919fe3be948c2b61e0,0x15a00f8e15b815a815,0x7019f4a5a0f1dc15b8,0x378e8c15c8fa523705,0x70483415d815d0fa52,0x574057205]) (by decide+kernel)
def stopd8_9:=stops 40 [0x83a860c615e0060caf,0xee50bf3420c1f600d0,0xee5001a3b8a15497e2,0x345f94ec68ff2868c1,0xcc50aa4b7177285bf6,0xaa7b94ec68f72800d1,0x714005f14005794341,0xf94945f14185794005,0xbec285b94b05fb2285,0x1df285f94ec5f94305,0x32fca0d997e50354bf,0x5f94985fa0285f940c,0x5027cb7a450b728112,0xa5f90a942fca10997e,0xc50014e50934bf2836,0x50016]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 226 700 [0xe26bfacfb99a598299,0x7ea8702c90851ad264,0x28e1aa270dc85c4680,0xbc30f972083ad743cc,0x63eaa0f85934426882,0x48451cbd436680443f,0xc80795a0d02e1083d8,0x7b26b2902bec78adf4,0x326fd34d675eec86e5,0x5feb269a69a69aecd1,0xb4bc41f764b7e8d988,0x6f4c923d092cebebb2,0x6232f5ac8a8e38a274,0xa7e683a320987825e2,0x484261baca3f099ed6,0x75cf60ebe201e7fc27,0xec943d1ad3a46e0a7f,0xbcdda3f82217187c20,0xb2bb272322313a0e69,0x748a4593a4c923271e,0x598700f3e5624e20b2,0x3ae1f9b760f27084a4,0xdae7166a99209364d3,0x693b23669bf66]) (by decide+kernel)
def stopd8_10:=stops 40 [0x2928b62830a72800a6,0x29d8b72960b76450b7,0x32dca06a96e3be50b7,0x74050b7281865b941b,0x10996e50224b72930b,0xb72836a5b90a942dca,0x1232dc028b95c50934,0x68ee006848ce6177,0xc5dc015e2ee10bf177,0x9868fee463f8bb8c2b,0xd1dc00d1549dc61a3b,0x3a345f843560fe0800,0x1de00d583b99003477,0x3477003460fe0068c,0x68f1dcc001a3b180,0x1a0c75003478ec]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 206 762 [0x4d34d8228d9de8d359,0x991b349e87a64d34d3,0x2b4ec41e492d227a26,0xb7a074776722cebebb,0x30f84cc4dc66fa2429,0x44253854beecd54421,0xe9b6883245128adbb3,0x5b7673a3083cdb4d62,0x6d205824627227a32f,0xeb452452d4fc8c20f3,0x98644a21123110928c,0x24e26a84944ec95446,0x32ad00652a25123a4a,0x1675c3f34eb2c22446,0xa6abed355f59209d27,0xac8056b257638a2759,0xf66ec4592299161d93,0x656172403f69baf4a2,0x34055b9bbb24a394d,0xd4529396c5746dc41c,0xda8a7edc59e88dc8a3,0x5646e453ec9adf92a8,0xfc48d2fc926bdadf90,0x1448d2fd97093057c6,0x2691c91235df65947]) (by decide+kernel)
def stopd8_11:=stops 40 [0x39870034730e0068ee,0x3b832c01a3b801a0a3,0xc1ddb001a3b801a14f,0x68ee0c30068ee0068,0x1a0893b801a9877200,0xd04f9dd4801a3b80,0x5f9a9460fe346061de,0x8ce8fe33a68bf19d30,0xc947fac68bf3d9305f,0x4851fcd6e2fea1a2ed,0x5345f3938fe29a68bf,0xfce9c415e36e20bf16,0x2209f08f104f847882,0x2bfa5a2fc98ed17a4c,0xfe4b457e4b45f87dda,0x2d1fc27768bf0bfb45,2]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 223 719 [0x6a4fb2194819a1f499,0x7d243351af6c395f66,0x89f430103000eb324d,0x33803370bc43361c16,0xb4821127167f43290,0x180cd00ccc0cb00c98,0xe4992830702d72bf0c,0x84016c0765ea0ce80c,0xa0e85b206123219d81,0xf4c16e8e0cf067f42d,0xcf52e0cc6fb30616f1,0xb2f8e19b18fa17128c,0xf1dc19e019184a32fb,0x218e1700eb4b9855a0,0xb98142e924baba19,0xc33e63a0ce40cf40c6,0x1738174819f8e47867,0x2ea02eb033b033a11e,0x26c85dc03c1e742eb0,0x342034103400d8fe07,0x1d3fe6753b276c3430,0x7def0d140d100ffcf4,0x1a414868e721a312eb,0x4e141a501a480e1a20,0xc1a612c34b3d4752d3,0xa701a30f71c9869a78,0x8696068e6d869e1bc1,0xf1a4aa67afbb366d61,0xd20da1a01756f50d40,0x1a993a506a406a24b0,0xae43540edd0d04f19c,0x9d0d100d089ba6de8e,0x2a83491ecdf8ccd9e1,9]) (by decide+kernel)
def stopd8_12:=stops 40 [0xaf263805f801168ee,0xd697e4c60041dc4c79,0xf729105794b882fc41,0x25f8c98c897a90e20b,0x40c89fd90644afe832,0x64e017e0040c89dc00,0x7f9064caf0fb1932bc,0x32bc00c9883b8ebc41,0xfe900b719318578019,0x41ddd3215e1f7d0a,0x15e13a16e55620bfe8,0x15fd0015dd0017dd00,0xffa15597fd2517dd06,0xf4985fa0e85ff44892,0xa20af3820bb171105f,0x7dc02bc784417e4c]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 221 853 [0xc0918938ab957dd1be,0xb2348301beeabf6741,0x9fc8bb7c0286c8c4e5,0x3879086bf2ba4f66d,0x54ebec7260110eabfd,0xebd3ecea77aff1ae3a,0xde605a26563e297f9e,0x8602a6681cfca46e93,0xa05fdacfcdf1de3dd9,0x89c59f9105aebf6730,0x8bc627b376878b2baa,0x6600f8835f9004deb1,0xd25f7da9be923f1a5e,0x7f1e5ebf210fdb0a08,0x77542948cbc0110abe,0x6f337e9a6eb4ca01fa,0xfc73187efb537dd09a,0xd307a4aec8261e4b9,0xf33f6cd34d2f0f17e2,0xcfdd356f8ed63546a3,0xef49a7d9273bbbe47,0x7b7f49c5d5ebe2f07f,0x5d9f6e617fa4e3]) (by decide+kernel)
def stopd8_13:=stops 40 [0x7f00bfc900afc900bf,0xdc004403f84ee017e1,0x6017e91700bf002201,0x5fb95c02bce402ec5c,0x86017e4cb00af26580,0x5780805fa46c02fc7,0x85780805700805f008,0xc5fa6805fca805f401,0xe2ff00bf17b805fc02,0x4c2fd0402fc30e017,0x5c5fb6805f844c02fe,0x5f87d95e1f668257c0,0x87d89d95e1f635a578,0x87d88307787dec1077,0x87d889877a00fb1077,0x1b9105ed20fb1077]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 315 900 [0x4348b97a9ca366dee6,0xd3eb72fa4f725793f6,0xd387b78716af29bb0,0xaa1a279b90bdcde9bb,0x38dc0643f6c35f8b97,0x592bc9109e8a18af89,0xa9c7eb76cf07f1bf48,0xe69a6f03d22f28ab17,0x7bf6aef2ea351f99f6,0x49c5d5ebe868cef6ef,0x2ecfb730bfd27ebdb6,0xf49fea869f13cdbdfc,0xb70e1d034fadf31afa,0xba5034fc2d5f0e44d3,0x57d2164af9bf526b7e,0x2f13edcd29efd64f58,0xdfa42c95e4e37f6517,0xbdcd6e44b6b5e9328,0x3f742463e2172273ba,0xfbe939a69a6d05a46c,0xdfef89edc5d9f1b57a,0x3e834aff13374fa61e,0x9b51741f3d9b57a61c,0xb3f9a55fd748b22767,0xbbb186197a9b797add,0xbf12bc834db9a98b07,0x56f716afdb574fbe9e,0x76592a4a91da7aede9,0x662f33fb2f5a6b12a4,0x765f637d66756fd07b,0xed06a5fa551d7baffc,0x4febd9675d1d7f842]) (by decide+kernel)
def stopd8_14:=stops 40 [0x82fc40ae97a20574bf,0x906b4af0bfc857a8c8,0x3739041da3739041df,0x9040ae9db9040ae9de,0xf519c820efc81841d7,0x83bf2083077ecc820e,0xc820efc82261de8320,0xc857b2c85784c857d2,0x9857a0c857e43057ec,0xbb493105fd2c857e4,0x96882bcec4417e39e2,0x41a09dc17e6824fb,0x17e20c1fe17e0041dc,0x7d254417e802fc41be,0x85f882212fe905f883,0x2fc615e17e00af0bf0,0x17e13e4f85fd827c]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 206 947 [0x2ea9b2fc9e9bd772da,0xd3ece614c224f4c577,0xee58abe980953f49de,0x3773459def52a24ffa,0x6c9adf85bd88493ec2,0x5773c4829fbb9e2ac8,0x79a7d9c76e6d444cc2,0xee4fa9d5cf4ca37744,0xa96fc2feadddf38df5,0xeaf5f49a59936ee2d5,0x952f0fdeebff4be967,0x374be8bfa3fbba5d6a,0xef3fc2eefdbb4f7ec9,0xb57489d4aaef3d9e3f,0x135a58ca5e6f5dc7e9,0x8024d3fe6752271ebf,0x1ae63be26140d7e44c,0x922e95befdb2f1b5f9,0x34bf9d640fb187f650,0xc3ad20f890fdde30dd,0xd872109389a8f5bdc3,0x14d54b98049f1da]) (by decide+kernel)
def stopd8_15:=stops 40 [0xf1057849882ec8847f,0x81ad3b84ec6b49f72,0x695e006b4af7311fc0,0x6c35a4fa61ad27c60d,0x7e21264bf13b0020ee,0x837c4ec4183fd23c41,0x83fa909d8837d009d8,0x4c20fe080041dc1000,0x905fbe1057ba105f84,0xe8010a0ee17d105f88,0xf883c5e883c5fb0105,0x8307f8e105b8e105,0xef600041dac00083bc,0x83ac0083c76801078,0xe0020e71c0041de003,0x93001077000a310738,0xc80083b]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 241 971 [0x8e879c6c55e366c587,0xe0f3c27ea0934fb3af,0x907a2783d005261e71,0x798ecb87a607a457fa,0x3d42dfc763e7b0f489,0x4cf4be5f678b265fa4,0x868f5d69bc722f6e0f,0x45fe27675e6466d6b3,0x61ea8af24c3763f599,0x64f07b007ae7d0f581,0xb25c7df6debf0f680f,0x21134bc3c5fa1edc3d,0x649ceeef9ec3da0ead,0x74d2e1ed9e0fe1defd,0xff5ae5f07b857e1ee1,0xa6d6a93faf675dac75,0xd6aa6d3f36d5d0f747,0x3aed221ef0f4d36d2d,0x4fb24eeed7d277b4fb,0xd3db30f80161ef9e7b,0xe576a99d6bb68a47b2,0x54cecf949aafc3e11e,0xa8ca9355f87c2328bb,0x84e5661f104fcf61e,0x35507c24aa454d541f,0xb18edd6a83e309a915,0xa9a29845d9ae61eb0c,0x9fabe2f64e0c3d7147,0x33d7d5f176289c3d81,0xae517faf61ec0ca8d5,0x81f215fb2a2d4cd5f5,0x5e272fc1f2]) (by decide+kernel)
def stopd8_16:=stops 40 [0x3bc0581077001058ee,0x20ef0020c1dfb0008,0x480083bc0089877a00,0x7f001060fed80041fd,0x41dc0044c3f900010,0x83c77300020ec600,0xee001841d40041e3b0,0x8839870010730e0020,0x883b832c0083b80051,0x20c1ddb00083b800a7,0x20ee0c30020ee00,0x80080893b800898772,0xde00404f9dd480083b,0x1877883030efd82061,0x42061de2064c3bd008,0xfa508307f6c9420fea,0xbcbf942261fc825083,0x52c417e20a]
set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 322 998 [0x55ff3236445f1a36bf,0xe4e25bf0b5bf38cae2,0xdc2ded993483664b3,0xdf8ebddbea12531a26,0x8c3bbd0367e3a8180b,0xccb88a9bafccb598df,0x97a57b3e3cbeb1e194,0xf24fcc8fd8bdb3eafc,0xb35f9394ce46925b5b,0x6fd029fa11cf1206b6,0xed2febf5bf0b224abf,0xe96ca5a6669a6926b5,0xfc1afd3f6622c8aa25,0xe4dd153469242cb697,0xb59e528d34d2fc9453,0xc94f8de28fa89274b7,0xe18f98925450515d5c,0x6696d97b2734d4f9a6,0x6a35f9bf49f44480a2,0xfaa24153254d16f44e,0xf8bfd349376ebd5f53,0x7235f9bf592b28baa4,0xd351256ebff7d3157e,0xfa9626adf859b01c0f,0x763f565a06cc8dafcd,0x5f908948a28b18bd93,0x312a299fb5bf5ff615,0x3db5218d7fe9d1b91f,0x6f455fec5561d0924e,0xc4f674a6242fdd9517,0x446fe44aba275fa048,0x70484492d1ed29245a,0x5bc117bec6abf36bf3,0x46f3bebdcabf60d7fe,0xd636cfb8bcb6cfef87,0x3ee28ebdf8edbbea3a,0xabffacc81fd77bbf70,0x13afe7b8d1ba697ee6]) (by decide+kernel)
def stopd8_17:=stops 40 [0x37d026106fa61060ff,0x8882fc29c415f49308,0xf883058ff0b5105f95,0x417f4841637d0082c6,0xbd10578a8882fcacc,0xb1fd46cc17e20ad4bf,0x7d99c8fe67260bf51,0x644183fe1082ee1083,0xff1056e5f86c882fc3,0xc7fb61060ff1951060,0xed105f883432ec4185,0x5a20bb7351fdccc7f3,0x3f9a2882fcb0c417e5,0x6f88dc5fb9b8fe57a,0xe4417e8042e37d0361,0x127c7f49d1fca]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 248 1067 [0xb5b76df6895b0e56fe,0x7e276dee1dd1a36f79,0xd7877bf458dd34b93e,0x1234cbceed97be2459,0x77438c3f79d56f2dc7,0x4d2e756c28bbc1fad8,0xc9443f31d27ee70637,0xbe6062fd0f37cc0fc2,0xdf678e4d2ceb8fee79,0x22e5c8c4d323172f0c,0xb51cb1e51f917ba373,0x2118118319d174bb36,0xb9366d1904c28150b3,0x85d3a55922cc28fe6a,0x46337ea76e1fa3c944,0x1f7f24621f93bcb51e,0xa07deac5265f217b68,0x661b79b56765f5a4ed,0x9fd4cb53e76cd249d8,0x135af64edeb3d751bc,0x8acea5b7aff337b4f9,0xe716bcddb7bafec28e,0x62f98d3abded92f737,0x81f6e8edd9ab4a449a,0x461f6eaed69d10ef54,0xd7948cbce839300ef5,0xd7938f2cebe2912]) (by decide+kernel)
def stopd8_18:=stops 40 [0xe763fb9c8fe29a20bf,0x5f96a882ec874417e,0x85c6fd26c20df3471,0x2882f9cfc7f73d1fe9,0xfe57620bf2d7105f0b,0xec428e97ee863fba08,0x28c7f229105f883492,0x141cc27220bb7451fd,0x202507a8404a0f7080,0xf708e941ee105283d4,0x843c5e84605e8438a0,0xcb085f840c5d840c5f,0xf4202007fb20800fe0,0xff080051fa101003,0xc21c007fba005f8474,0xe002f]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 235 1083 [0xe8de4fea670a4ebe7b,0xa364ed3e6bb2ef59d7,0x3e59d7d0e77927a64f,0x19798ecbc3934ffb19,0x74d2e759d7525a9f27,0x197d3fa91d5a9f653f,0x594fb2765f6753b3a4,0x42a9131b2f1a6f655f,0x768146f45ad50f24b5,0xe555dec41460cc2626,0xb7afe6515d45772b33,0xf5cafa2064b3c2d173,0xddbd6c939a6eefcdb6,0x64adca8db3dd7d8a88,0x5e47a5a5627c0a675f,0x5afe67c5a5b0fed927,0x6cddc94cf952707b72,0x92549e83f79355dd37,0xb313f051ddc8d564b4,0x737755bbb03f2af27e,0xbb5ae46a82cf9bbad8,0xdfb6b85c1daeca6bb2,0xa137d211072516793c,0x1ea55924e6bd19ee4f]) (by decide+kernel)
def stopd8_19:=stops 40 [0x3bc2300076846000ef,0xe00eb0800f1da1001e,0xc75840018ef0810,0xf0801e1de1070039c2,0x3cef0cb0800ef00f0a,0x40077044c00ee08005,0x802c1dc100163b990,0x3bc2020076840400ef,0x400ef080051da1000a,0x840015277ba0057847,0xbd0040077840c30077,0x1de1000449de1004c3,0x13200ef3800af08700,0x40ab00778401a8ef08,0x57840120ef09700578,0x1003f0202007f0090,0xf040028fc080051fc1,0x23a007]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 541 1113 [0x64f7695d0a17b24af2,0x75285e69859f14a34d,0x2dcb14d64f66d8889a,0x81359f4acf92366451,0xa6cb7b53381077b52b,0x59f346881ad912b469,0x359a493c557e50bfd6,0xa64df0d06df49e65a7,0x36c4f533f4d8a2349b,0x93dd58451a6dd12ded,0x46fd6670a6b2b7dd44,0xb513d9a694d4f8d617,0xed062ff3a39a89cb73,0x6c2e722a62af54d661,0x144b6d6a9a4b321768,0xf92c91b6988b5caaff,0x174515f167166591ac,0x354af9787fca271371,0x326186b6d669245ad6,0x4bfe517abeafb3e6bf,0x44c452c53c5a449afc,0x536c42c9940f807d0a,0xd964807d0bc43648be,0x9359beb5797f91328b,0x282d1ab66d255e357f,0x3f6c2c95fbe2945e69,0xd51afab33a67d2aaa2,0x39e523acf97be96049,0x1fb1e22cd27a46c086,0x9a2e5173b14d159175,0xd1648125135127847e,0xb33e1791a2c6c08608,0xc5542fd968c5efa4e,0x636345f662555517dd,0x45bc5ec65c49c8dfa4,0xabd543153127fc45d7,0xf46c2ff2b2bdda8445,0x59d07eb33e750456c7,0x71b4f8b3c91c71955b,0x4e5a676b49afbe7918,0x6940a309c2748fc544,0x8235dbc2fefe9ae527,0x9d50c6dac6e567ca80,0xaf601b785eca08ae8f,0xf953b28367d2f899f3,0x76276b4311b57c95ec,0x82249035e17751fae0,0x1b1390df80861ccfb2,0xa0467c69c7ed7883c3,0xa157a35ab66b4aadc2,0xe064fda65b208ac892,0xf0b80827da5c360431,0x1bf326fbe958fc46d9,0x7a93abffcafc343117,0x1f018a43b2ff2291f1,0x77d12fff7beca11b29,0x6c8ee44e5e254c2522,0x7bb23b2723b90855e6,0x39d99193dd92050262,0x48b480c72ecca81521,5]) (by decide+kernel)
def stopd8_20:=stops 40 [0x80020cfe0dd0800fe,0xf200800fe08002a4fe,0x17c10e003f8200987,0x970800fe080201fc70,0xb02300077040120fe0,0x78ec0800f1dc118003,0xc770408700750400,0x83801cc100063a820,0x770078570400f0ee,0x77040029e7706584,0x80051dc101003b0202,0xb823a0077040028ec0,0xb82000833b83742003,0xb82061803b82000a93,0x24ee080261dc802003,0xc0057043800ee08002,0x8204c803b820080771,0x102ac01dc1006a3b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 569 1235 [0x86b75fccecb4477579,0xdd9014a43202945a62,0x87cadb3dc0cf203ceb,0x5d787ae2f0330dbbb2,0x927676bdd69dcc8f6d,0x79bbb328544ef750a8,0x17fdbbb287f6a15232,0x6cb1fc3fbd7d7f012e,0x1701788d3407a05e4,0xbc8d90c7ed67540a2b,0x288d02e02a0900f410,0x6631f91a6ca2f35952,0x59d54e88181801a6aa,0x8d358246ca7a31fb,0x8bfd8fcd655da2340c,0x24d117948ca6b269a6,0xc688d021806469a6fd,0x29c26811a11a6fd1b5,0xbf63f359234d363f5e,0xacb234469a69a69a69,0x1b204884659117caa9,0x5e146f473c63f34d36,0xd57c8cc409111458c4,0x435923408a098646f8,0x7e4681ee119ec55024,0x5f6e4462045046a78c,0x792be5e945e5a3e294,0xabe3223f7f44a526bf,0x68b48a80860d34df12,0x45045c468c7eeb8ca4,0x1a945010c1a6b045c9,0x6d47d44937c5f65179,0x50bcd6b3a469089a0c,0x51931c5134d2b1fa46,0xca262a53536a174916,0x102a4911b11e713589,0xec09242f202c443149,0x42f34d4f68db01621b,0x3794638636f91711d,0x71d2117a688b35ec7c,0x88905e001bc3b6340a,0x53ac58511bc5514a6f,0xea78f461ab6e3ae243,0x52814610bca0a2b100,0x3746c44d00da359394,0xac10225465c6f440a3,0x19e1780a305eca22d,0xfd0bc6cbd2aad674db,0xa30cffe18f1891944,0x4d45b4485e06600799,0xe47fce93df45603842,0x7978a5297c2f257933,0x7455d31f312528c0a1,0x7db9d7da88181e4605,0xd032eaac436af91be1,0x1b71db123a895afa51,0xac4f45347e8be517b5,0x4306b890218f58844,0x2fa8c6a23563a83ebc,0x892744d517d29e8b1a,0x4086217ae09689a6f2,0x79252057d945e2e5e3,0xf3126abe95f42cc6a5,0xb943756e762ce39e3e,0x17ca4365efa40e5178,0x5eaf90d8317f118fd2,0x2ff3d13be71194]) (by decide+kernel)
def stopd8_21:=stops 40 [0x7040120ee0970800ee,0x3b42021877840032e7,0x430ed082861de1010c,0xbdd0c2bc23a1877841,0xbc20618c3bc20548c3,0x30ef083261de8020c3,0xc1857843830ef08112,0xc20cd4778409918779,0x7784b8c2bc20558c3b,0x14a3f46482bc20c90,0x8bf7528bf092851fa1,0x202947e040528fe392,0xfe092851f81250a3f8,0x47f04941527f047528,0x7251fc1254c3f90049,0x5f849520fe3928be08,0x24c7e840498ff0839a,32]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 295 1260 [0x414e41498142c140c2,0xc82dc004b82a59e01f,0xa2c002bb9615a0162d,0x8b74785a600d20917c,0x55617f934a203e8cf,0xc5bb3de2d282f9453f,0x527050c050409afcbf,0x40314153086bfc53a0,0x6b15a415841560155,0xb1e0b040b022ff15e,0x500b4e01c60b460b34,0x33e2db82da848b640b,0x88b7c4a2de82f16f0f,0x3c2e2df8627f55f46,0xb27d551704b1d67c5c,0x1708170417b7d276b1,0xc609c5c505c405c315,0x5c5c90df45c805c705,0x2e502e2e09f49c5c10,0xaaff33e74c4e5546cc,0xd8bc5cb0e9bd2ab6b3,0xcc9ff862ff2bb01465,0x3785cc0eddb58b965b,0xa4ed62e68aff2bf29d,0xbdbe938b9c0dfacef,0xbb3ee1b27f0bea61bf,0x105d03c362e2e78eb0,0x8e17181748f2be745d,0xe702e38bfc0c52c2e9,0xe4006282ea1ef7dbc2,0xeb7d34befb6fa2e882,0xa4e4e2eb02ea9f7927,0xd8bb01d8b175c1758f,0x9eec5d905d605d63ed,0x6fadb66940a93927f4,0xa374b0edae2f17ddd9,0xd97f93fadf7c4ecdbe,0xc2ed94f57b5b8bb443,0xf617703bb53ceedfdf,0xfac5de3ee2ee8b69f0,0x2ef82]) (by decide+kernel)
def stopd8_22:=stops 40 [0x2fc23a4c7f844c28fd,0x87131fe8022637dd26,0xc4f844da8df3898bf0,0x4147eb20808fd0974,0x932fd91c2fd93a2fd9,0xaf64f8af0827a5b840,0x1163fc209297e14e10,0x841458fd0808b1fa10,0x1637dd162fc23a2c7f,0x70b1fe10224b1be802,0xf0813258df3858bf08,0x44b70839e5f84d458d,0x101583f4205e95e105,0x60bf7560bf096051fa,0xdc7f6810b7b1209f39,0x7c1fc27c2fc3]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 308 1170 [0xabfdeb4a9eaf6eaf87,0x82f004d3ed2fcddee,0x2f02f096f13df0d42f,0x43a30767fa6ede1fc0,0x43922bbd6a69e48bb4,0x495098bc60bbe0bc4,0x25827179415e83c5e4,0x9f81892e138bcc3d1,0x138bd07ac24c0ac5e7,0xe7a0ff2285e40e8932,0xff77ecd2f449a3cc8b,0xb45e705e62c2f282e3,0x36c5fc4b3e17a01bda,0x6f7bd17a487b7bc49b,0x5eb15fec5ea049c29f,0xbda43d85ec0eec776c,0x5ef15c5ee16893a0,0x893c438a2cec5f105f,0x77bab449f29fef579d,0x745f209128057b4bf3,0xd8be6584a13df62f98,0xe02f02511e7bf00bc3,0x98707679db84a33df0,0xf4bbd6a55c4a405e90,0xb43bdf0be83ac25290,0x7717d4129c3b1298db,0xbec0bf0bb31f87ff6,0xbf275ed6b17e017dcb,0x7d82707f22fa96fbf0,0xe6efe17dc2717e8eb1,0xb17e42707d818bf02b,0x21c59e6c2fd1e1788e,0x416fc5455a04cb04a9,0xc8bf62317a8176c175,0xbfe0bfc0bfa0bf827e,0x5679c7f0c020c004d8,0x27b64cdb3cc3c5c3a7,0xe2d7230116156c1330,0xfb8c0a0c080c0675d5,0x22d58fc3c602391818,0x1512a885187f38c55,0x102bc8c0e0bd67dc5c,12]) (by decide+kernel)
def stopd8_23:=stops 40 [0x47e840428f98c10bf,0xfe7e84041527e86e84,0x893f5004047e84042,0x8f811de11f023fc202,0x47f8405c0ef7c08af0,0x23fc202907f840ab0,0x44808fd080971fed82,0x5a04047a84041a67e8,0x7e87b822f43dc2023f,0x21ab3f417c2f4202f8,0x10849fb182023f420,0x6847c08ed08f811fa1,0x2d93f4202e076be045,0x2023f42055823f4202,0x202907e84b822f425c,0x3f42021973f41482f4,0x938b7080971fad8202,0x99c7f0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 557 1372 [0xc1263b70ff947f992,0x2111f458d0c147377f,0x306148c165d8bac0b8,0x411df972d97ea3068,0x9c7ea3071f15019a0c,0x4c5f361840249c60f2,0x94819c2df0bf611214,0xc76af230916c7ea308,0x34c181ce461406130a,0xc1858171ea30a94ad0,0x1a2caed18641860185,0xbdd180c553f1461b06,0x3f17f0fa4c9eeced53,0x28c165a5f6e3021e95,0xaa30e007d830883071,0xa3d2f55f868efd2d24,0x189fd5461511c60c3e,0x34b1ddb1814f0b8bfa,0x7db8bfc2deb27d5518,0x7934f5d3a7f363bf7a,0x31e57fb17fc2a7db9f,0xc005206416575bb630,0xe6db559ddbfbfbd58,0x563008741f6adeb186,0xda7596bd18641820b7,0x61e061d3917b42ce90,0xc0bc1c31004e30f9b4,0x9655cd862219c6210e,0x24a8b1a432a6f9b1d,0xe05dd05d705c215159,0x506240ef3631188c5e,0x629062806270626062,0xcd062a05650efcb8,0xc5a7dc62c062b061e,0x90bae6c31784938c5c,0x4638bde7dc5c3152c2,0x2154718c4278c600c5,0x73618cc54527efcc63,0x15031182b3048d0c68,0x831b00728067031a83,0x8a8e46393ee31c031b,0x87f230e828b563f0f1,0xbe07dc5c4152be90aa,0xf03b18ec5463a21fc8,0xe05c505670aea57918,0xf82c63e063d05f105d,0x63a0635395a320031,0xf190c1908a464100d3,0xe0c8c0a32298c6442d,0xa06490634058c900c8,0x5f337b464c064b064,0x510650064f064e064d,0xd3b18d854ef7677f46,0xb1e939dfdb138ca47,0x8dc16315929dc62406,0xca80ca67d03ec19041,0x946570656065505938,0x11c60c1e93fd3b1884,0x94183417b7d2794642,0x9c6430638062c1518,0xfb3765465a06590658,0xe9fc8cb60c4c1d273b,0x3865c05c3f58c887d,0xa877eb1974032cb0ad,0x938cbc0a32e032c032,0x93145df05c60adab43,0x51c661066001e32f9c,0xca1631a03311cc3f3d,0xf0e3138b45c705690a,0x3280322831c83168a,0x40cb20cae5232b0064,0x990161c663051648cb,0xaba87571888261f91,0x3e1c65105245fa05c8,0x827145f509e4665058,0xcfbab18a0198ceb199,0x482c6683ac64b39199,0x8c6610ee3358335033,0x760c662b18a45a3360,0xcdc0cda5853b8c980c,0x2e482b584851555c8,0xfbb7719bc1828462ec,0x5935de5fc338833812,0x2e3d]) (by decide+kernel)
def stopd8_24:=stops 40 [0x5085f8ab8fe1055cbf,0x7eba145e847428fd1a,0x7e8417b147e8414106,0xa3bc20a987e840c314,0x82b81def8515e11f0,0x844628fd0824228fd,0xe93384147e849c28f5,0x8bd082ae28fd267145,0x51fa1147c51fa2ae2,0x851fa10d2c51fa34a1,0x6be1456847c28ed08f,0x3f420a2d93f420ae07,0x3f425c20a3f420558a,0x51fa1050cb9fa10548,0x818a5f8414b8fd6c10,0x3f4375d17a76610bf0,0xeea017e71d17e8023a,0x8f9d1d]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 284 1388 [0x2f773a339176ee467b,0x3a1f81a00391d2d28d,0xa339846bb838cde736,0x63abce96b46bbcbad3,0x760919d419d02735d7,0xef20d69d19dc2bbd86,0x23d77e8ce03ad7481c,0x3a33b833983059f467,0xd05c6710df460c3edd,0x67909c6780b5a35860,0x7a5a543d5e0f7467a0,0x8e19f019ec18284777,0x2e502b984f5167433e,0xec33f833f12fba2ec8,0xe8d002d15d036383dd,0x8d062d1a08249c6810,0xd6171eb6f665956383,0x85d15d435dc1c67b1,0xb00e74b1a35de5ce8d,0xc7d182cb13dd9dba2b,0x68509c68406802e8cf,0x3e93dbc9c60c3edd24,0x36657f59867f05c60d,0xee586861d74e93ddfb,0x938d0e0d0c5deb3b8a,0xa24578d103ae8af043,0x40e3a34504f741f771,0xeec0a229e40a215e34,0x8d180d1673615e4276,0x87b1a3c1a3830d1a03,0x76ee34801fddd9915e,0x691068b3915ec276bc,0xdad1a4cb18692010e0,0x506942ee9b7857c21b,0xd0d6f5dc6970696069,0x9d5b771a30a40a2057,0xfc1d5a34c06f03c3c5,0x60fd2fbb07293b5b8a,0xbb2f5]) (by decide+kernel)
def stopd8_25:=stops 40 [0x75c0ef7ce8af7ce8bf,0x8ff745b25fbae05784,0xdd17e156e8bf08156e,0x7eea417e11d483fc25,0x971fed823a3fdd0cb9,0xa2fd03a2f43147f08e,0x5fb6745fbad45f84cb,0x1082cbf0dd385fba5c,0x25f9db842bc375f15e,0xeec215e10564bf0833,0x9f0f9084f87c842fc,0x1065f85484197a57e1,0xbdf04195ef820cbf38,0x417e1561065f841f02,0x4a5085f841132fc20e,0x702a4bf0815330fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 379 1677 [0x2daaddf4b77031c35d,0xa501a6435197dd01a4,0xf6d9d3139551a68bb1,0x634a874de955ad3aaf,0x5eb6dd0eabb2dddb51,0xd2c0d205dca9e77c76,0x5634d9e3a0d0eab4b8,0xe76eeb6ea1b477deaf,0xf06973ec89432ad2ea,0x382bbbb7377a45d811,0x7cabfdfb6740a90e8d,0x10402a45a76ead3b7,0x2924c05112fe57ddb7,0x724ed2bcafa73e8180,0x728aea3129ceab0d3a,0xa7835dc91a74e7d772,0x971a84b0d400d3e2d1,0xc6bbcbabcc35100f77,0x4f7f0d4018e8d3e5dc,0x49c6a300cd1d2fca15,0x2ef8f64268eee1a902,0x4f019a1dc1c0cd0692,0x4a1dc81abb4e3f51a9,0x285c7ec8d4c00de0d,0x52cb75646a33c77772,0x581a4cff14228ef810,0x394682d19d2f1a9004,0x6a83db64f80a806a7,0x3b371e63f646aa06a9,0x5430fc0a5197a3559e,0x70ff9b0d5802347282,0xa074dd573e3be1ab4b,0x61fd8c357008d029a8,0x5e1ab41ac01abcf73b,0xac897f63588663ca05,0xb305e46a706912efe1,0x6035584e6c7b2db186,0x2ee80d0d6212357035,0xbee814a2d379cb40a8,0x6af29d46b406a825f4,0x15c31ad4b1dcc47d2c,0xd6417f1ac0db3786a6,0x71ab43b746a929fef0,0x15f7746aa0987671db,0x9ff4dcd13b021e2ba0,0x3381accbbdb6c90787,0x13c7ea35b94ad1ad80,0xdae4e9306743f067f5,0x1bdc6b601e1f6ba0cf,0xce29ade693f28]) (by decide+kernel)
def stopd8_26:=stops 40 [0x5e11f0549de15300bf,0x32fc2054f03bdf0549,0x11d1cbf3ed085b8434,0xa5f9c17b2fcfbc217e,0xfba48fe10b0cb70855,0xf8842fd4847f08a425,0x97e108c4bf382fe5f9,0xc186779c0c32fc2253,0x844e5f040c3e077847,0xa17e80e17e10294be0,0xef40f8af4011f1de12,0x6fa0081566fa009c0,0xe3f63f841fb2fd0049,0x22e37d036086f9348f,0xf844a92fc20fe97e80,0xf4c2bc23e98779c985,1]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 291 1428 [0xdbda9c7eb76cf17e07,0xa77d6028cbb2ddd885,0x3762f1844028c1adcb,0x81bb98ff93b27f2bb5,0xc9d97b92cfd5c771ff,0xcc7ecbd7aa95f7754e,0x8607d0c9de6eee3091,0x9347ef6b49029464de,0x2b40c70d1fb30c0c71,0x7d2e35d207ca37a6b1,0x4d464bfdd27d75fc96,0x5c666c09f2ee309960,0x18508feefedbb7d703,0xe41ae0f6dcbec08a0e,0xd835d1b74f22cb961a,0x1660b03bdc6bc11e35,0x786ba06bd069e2ee8f,0xd8d7801a6724cd8d7c,0xc6c106c005c7a8d7e6,0xeb77746942de655e7f,0xf1afc1854bbe1b0897,0xd68d2a5bdaf4c3179f,0x8b785991efc361876e,0xf7e97fa5e1fdd9d1a5,0xeeef7e0fc6972c2cd0,0x61b0c1b080fec2cd90,0xbb8c2c0b981a7406b9,0xbf6c3f1b10027c1ae8,0xb3a2b3a87e362977f4,0x6383631b677bb8c2e0,0x4f97630c035c006603,0xc6005e3ec6c01efd63,0xd8c320d72019872746,0xb01781b047bf58d405,0x1b20e518b3a1d1b1cd,0xcecbc18b3c43272f07,0x64d22cf80d9e6a60e0,0x25c7dd3b2f0fe507b]) (by decide+kernel)
def stopd8_27:=stops 40 [0xc7f083ae5f84e130ef,0x97e3a23f841d12fcc9,0xf03bc23e0893bce044,0xae37c2044c837c2044,0x85825f8f2842fc2044,0x857be385f847c70ef0,0xfce702bc21ce077be3,0x85f840ab387f9c2d92,0x87241fe12e70bf0ab3,0xe1fe7065cbf3920bf0,0x83c65f8438b8ff6c10,0x2fce1da97e52270bf3,0x1d34bf38e965f9c307,0x5f8f29c2fce25b97e7,0xd8e17e70ef4bf38582,0x842fc994215e71717e,0xf0]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 328 1737 [0x35e15eddfc5cda53a6,0xef564bdd7772be85a5,0x6fb36c020964aa9ecb,0xf6481bba01495d4155,0xa61f598256ebbb9675,0x5ebbb2d20abfcafdd5,0xee0f4ae9036eb6ea59,0xdf5c1fa574cd8920fc,0xd53b2249cefe03ec66,0x3d249fdf6c44e7749d,0x7d9e0649df6fda65b,0x59df49cdfb4b8927fa,0x7d4dd7e17b7d272ebf,0xef7ed85f6ddd64fe1,0x581d9f4e9feeb26ddd,0x85389192a176da3ebf,0xc3c39391dc0cb36ec9,0xf0fe20b040c8130af7,0x985130a57b697bd9e0,0xde81907ad0f4aba154,0x139b607c381907dbb6,0xc77b73bed246ef7f59,0x88224919508d29951a,0xfe48390536a7bb8d02,0x79b380a80935a3536a,0xd29bd124f78793964,0x475b1dc3e9adaff0f2,0x5a32e0d36277bb89c9,0xdf6d9e0f4b0538a717,0xdb4e289dc1b33c0249,0x69c849a5c40e4cf872,0xb775fbdee0ecfa5590,0x49deddef4ab24eecfd,0xa0fc927bb4a3efac93,0x13e0fe1d39]) (by decide+kernel)
def stopd8_28:=stops 40 [0x81c0af7d00af7d00bf,0x4216f02417e15700bf,0x8fe10894bf4b91fc2c,0x99e077847c13277912,0x99904f84099906f840,0xe1067cb708132b8df0,0x515e11f6a3bc23a797,0x8157a8df09c351defb,0x7db04d46f8491a8df0,0x842fc213597e1176a3,0xcea277a59847c77a91,0xe7c73847c4d677847,0x3e7533bd48c23e3bc2,0x84bbe2bc2055be3bc2,0xf03bdf482bc23e9077,0x97e057855f02bc2055,0x70905784e120ef0]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 255 1771 [0xed24ff65a7c4f3777e,0xfad5ebefa4e56f77f5,0xbdbf5c3d3e9fadc5f6,0x9db8757a61c3d7f57d,0xc544d5657c3a7344fa,0x850931467bd7da3949,0x1fe234bf9011223bb0,0x353cafbb17deac9de4,0x1657d97f261cef36fb,0xf7d60d80890ec3a455,0xf8bf8bb05d622fe21,0x8243f982eb27f5ef21,0x5b50fe97fd8a011080,0xea408082284e8a91d4,0xff6c3f7b6b13d66ed3,0xdefadc030fb7eb5d0,0x27b32b49f6c3fb27d5,0x2b31fbdb28e251d599,0xb96e80d26b76e44ef,0xf49ceecacdbb29dd9f,0x46dd00d2324a489495,0xdf6146edd8f28dd947,0x787f776e1febe051c5,0x6997f8bf87e4ddb3ef,0xe97fdae90112114557,0x77db602096f288bd28,0xcbfe57ceb84a3a5fe5,0x2ff0314b138a2a96af,0x406285ef7dbc9a2515,0x80945]) (by decide+kernel)
def stopd8_29:=stops 40 [0x42fc23aa97e32fc0af,0x5c2ac9f0896a5fbab8,0x84bb6086f841032fc2,0x7f2c5085784b845c6f,0x83825f84bb627c40c,0x6525e8e08fe32f209f,0xbc225d97e10cacbd08,0x25f841975c6f842c72,0xfa588fe45210b70869,0x41392fcb247f085925,0xbf2fdd647f085b65b8,0x3bb413697e77e3f843,0x2fc9b41283f49b4028,0xa0eed02fa5f927a8,0xc5f4615e2fa00af17d,0x141dc2fa28bd75b1f,0xd0]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 245 1785 [0xdf89f5ece1bf497f52,0x24ed0bf23893ea6c49,0xe1bfca7ec6fe09a7ce,0x3bedf80cb09cab27f4,0xe04b828dfc1237d821,0xb8e005beb87ff65fce,0xc7ec87e5fcee4812e6,0xbdab7d7a3ca3626e85,0x2bc0fdbd7c4b3e4513,0x524cd03c545a926a8c,0xd3eab6a38084c50e02,0xdfe0e04786fc090c61,0x92f42c70305f7dd968,0x917de93546150e4f28,0xdd7771c10169ed7b6e,0xf2bc3829f62eb2d0c7,0xb1bf4572d044706394,0x7ec8e063df23bbf36f,0xda77d7a3c23625285c,0x60819f7aec93e3f1eb,0xb92551f93afb638297,0xdfbdfab2383848d3d3,0x20fbf79e8f592151ff,0x755bec923ea3fd591c,0xe763fd5997cec7e764,0xb097e3f1c00b7d7f27,0xfc0e14039dc7093503,0x6f070b05e3848c80,0xc2807c71c2ce56c70c,0x70d0c3868b79f1c301,0x2726e4c29a5c7a9994,0x70e1ae5fac8e1a0e1]) (by decide+kernel)
def stopd8_30:=stops 40 [0x5f680057e814a0f9,0x945f681857e8005768,0x77a12f4bfd061e5fe8,0x7e83417fa05173a051,0x4015e5020141dda261,0xf281045e9408c2bca0,0xc09494bd75d1fd2fc7,0xee640141dca4e0141d,0x283b4100507780b0a0,0x200a0fe002941da080,0xdc005283f0100507e0,0x50773000a0ec600141,0xe0141d400f283b001e,0xca0ea001941dc10,0xb832c0283b87005073,0x1d8080283b800a7a83,0x4014]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 174 1806 [0xba6567e8520030e123,0x34dfbccd375cbe9326,0x92dfa2e6257f5934d,0x28d97080fc158f2467,0x908a3e4020a49c8058,0x813a48f4088482a1f0,0x9d2078a4c07d007d0c,0xca5f530fc9438a0f00,0x45f652b9a8189096f9,0xf3fab55b9a8bc7edcf,0xd068bcac56968ebb56,0x1e8234831f978b2403,0xc31f9a8b2e13653310,0x653b1facfd64934d95,0x1f81a83246fd60b598,0x28b2ef0234249acdfb,0xf5f56d944a557e9a6a,0x9fd24d3aa1b096895f,0x20643e12913702a94b,1]) (by decide+kernel)
def stopd8_31:=stops 40 [0x3b800a50760014a0ee,0x61dc800283b830c028,0xa0ee00112a0ee00a2,0x2818778051a8ee0990,0xe14a061da0940c3b41,0x83f014a507e0294a0f,0xf1351fc4d5417f2852,0x2507e8214a0f948a0b,0x9a822f44d41283f500,0x7ea404a0fd04ebe5e8,0xa5228bd5291fe30250,0xaa0be4c31fc53b097a,0xc63fa608ff51417e14,0xf0cd1fd8102f7c0fae,0xfa80f17a78517b705,0x669e2f51]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 163 1817 [0x4b6a8ac3f798e7e17d,0xcec1cd41cfc1cb01d1,0x91d3fe3a303a002f21,0xda8e902bf4eb23a392,0xff45dad527563a49f4,0x6dd73f496fd5a6fa42,0xd201c8cb6eb95a39e9,0xdc3921c8e942d3bc71,0x962d1791cfc1d28e4e,0xe825b55c8e980e800e,0x31c74907252daae568,0x639e71fee2c7cec74a,0x744074d168bc9db872,0x814931f38cc61474e0,0x67c06483901cf8e961,0xe4033c74f23ee1d30,0xe8e8e7da3fac74609b,0xa20a8f6cd0ea03383c,0x33ebfc350ea60ea40e,0x38e741a97e4c5f8ea6,0xbe718bcfc985027802,0x6fe408511edfc8ea84,0x3ab03aa9]) (by decide+kernel)
def stopd8_32:=stops 40 [0x6e1e276e1e2f43347d,0xe205eb23c5e8719e27,0x6445fd23c5e9ed45e9,0x6bc5e86bc5f86445e8,0x820c5d85c8fe15e3f8,0x86145c86145d820c5c,0xa00c5f86305fec0c5f,0x86d45d86205d86985f,0x2b0c5d86445c86445d,0x618bb0d78b90d78bb5,0xd860b92ec2bc31767e,0x8317618fdcbb3f50c5,0x317618c177b03176c,0x14831761a61768]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 279 1095 [0x3ab92f9a4dcfa956f2,0x9aee6b4c65e58eaa72,0x78da1d5897c987583a,0x3e5fa946e4aea07d76,0xe150eb6238eb40eb23,0x1c75d2de3ae0ce3ad1,0x5e2e8eb44da3b3f0a9,0x1afd5bc75f11c75a07,0x6fbdd50b4f23b083b0,0x528f61d8c1d8827b52,0xc83be3b103b0028ebc,0x436de6db55775e150e,0xece524a3f31d981d9,0x8ebc238ed40ed20ed0,0x75bbe3b183b09b45b7,0x76d3988920ed80ed6,0xf6f24770076f11c76e,0xdc877f91d6ce63b888,0xcf68ee623f23ad96f1,0xece5d33d9b112826df,0xb03b300c775198ee80,0x2e9e477207683e8a3b,0xb33a3bc1b63b483bb9,0xa476635eaeea876a2e,0xc2a1d90b735b2f9db9,0x3bd94a38ef40ef21b,0xf077e299b963be83be,0xa3f8543c09b4780077,0x8548f66d696d7154f5,0xf08123c18cc78236f,0x1e18b78efe0efc0f0a,0x78911c78807873c2a,0x8e078d078c078b078a,0x1afd0f1e23dbc44c07,0xc1df81e40ba3bf83bf,0xd2dfafd0f222d471df,0x30792078d078011c44,0x46691de8d7a8794079,0xe63cb03ca961e381e0,0x7cfba3cb83c11aeccb,0x6406b47983dfa1de86,0xfd9687900783240a1e,0x47843baa5bb2d7755c,0xd1e143a3cd83cd18fa,5]) (by decide+kernel)
def stopd8_33:=stops 40 [0x1c08bd1c08bf6438bf,0xd838b71c28bd1c28bf,0x6497e37e38bf1c60b7,0x2dc74c2fd00e2fc70,0x38b7a438b734d1fc71,0x28b71c08b51c08b764,0x16e38fe4b71c28b51c,0xca5a5b8e0c92dc6fc7,0xd34b71d30b74038b71,0x2dc76a2dc705c96e38,0x9608bd1c7fa5b9fd8e,0x1003fc90fe48117e1,0x3017ed0017e90017e9,0xeec0400fd040051f20,0x100307]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 276 1948 [0x48534d34c4eed70224,0xc3892a469849ddf604,0xfd2797290fd28098be,0x40a509daf4f3f9290,0x3e8e79da4903e8e797,0xa03d1cf77a06c2aad0,0xe52cff94a405294bdc,0xda43a17ba49449f1fa,0x15375d97baf2cd493,0x6947270a4c0648a41f,0x4e6a39a69b4924a9bb,0x496849c91c8d35c28e,0xe7818e2d77dbcb824f,0x205286a2ed7a79e5c1,0xa0529cf74b2379e446,0x12270294e7b0494555,0xdc4e38fd7964769225,0x12717b669331272a49,0x7969955c7d1c5d7978,0x4a0ce8e6969c7296d6,0x9d1c959a8fb77fa561,0x3952ce8e6b58c7cd25,0xa8b66ced346ccf98fa,0xfdca58bb9459d5f204,0x71e51301382b7a5b59,0x257ab3ec32b87a7317,0x5255dc79459ebfab3e,0x5c3692c5dc79b0e04b,0x979f5751e7135055a6,0x2af23d62cf0246ab]) (by decide+kernel)
def stopd8_34:=stops 40 [0x3ec100987ea00400fd,0x3f490fa48117a08010,0x400fd0402d1fa90100,0x181003f4100c07eb40,0xf040081f208009b9fb,0xd0028c1fb38017f887,0xf9c0051fb887dc428b,0xffd0ffe8c17e3aa00b,0x8017f58017f580183,0x80dc5fd4005f8948ff,0x183b58020076b03c56,0xff000af600261dac00,0x103bc00fc95e0056ca,0xf000ed64c001dac00,0x2b67680bc56f80056b,0x3000]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 494 2002 [0x1041a893a636ff251f,0xe3d5d3ebe7ba3ef1a8,0xc63f55351274c59975,0x6c19518c75f1f58a4d,0xa851f81a1f7c56cfce,0xc447d1c7e107e01540,0x945d1147e407e3158f,0xce33fdc567471f981f,0xf408fc050fbe33a38f,0x83f603f583f503f483,0x7c988bb4455f2ce3f6,0x1bed6d3b16b59f7fa5,0xc07b2ad67563f783f7,0x6d52f17678b31f7c1f,0x5d1611cd130fc02aae,0xa47f126f7dac12b7ea,0x8fc20fba0fe60fe42b,0xff23f111f557c72c59,0x3fa148a3f948939236,0xbebc7ab1fd41feedbe,0x8fd549c71c598fc62,0x78b63c8fda0fce2b4f,0x71f397e61fc4e7363f,0xb238a2cf501cc1f641,0xfb8cc7da302a1fd8fa,0x3ec92ff55c70c755a3,0xbdd17e6171f3f20398,0xf40ff25bcc3fc00399,0x88fb46acc0732de48f,0x575c0687fb3eaa8e0,0xcf5604b0a637e261ff,0x4aeffca616554dfbff,0x7fe07fd2ff80f47e9,0xfb62ba6fff3ef44096,0x77dc812c5ffe78fee0,0xc81422bdaa83977b57,0xff97fe1a88b9d46d8f,0x6f45981602b1f70da3,0x4f96bf3af33f53c6ec,0x9404709237232f51f7,0x3c80023ffe3a8fbc5f,0x5688f80936e36fdc8b,0x2ad49171002012c6a0,0x7d7503044b171147f2,0x900c94200c2008959e,0xcabeab7aaf92bf2a02,0x4b4a8fad32c80439ca,0xf8a6fe5e75b07cc201,0xe100c4bb692ae96e,0x5040484041cedfd249,0x807020a080b1ef9e40,0x7b432625d480d080c0,0x1e4901c7380f47c74f,0x75b47d480f2f5af8ab,0x72aaaf4a6ffd60a80e,0x408040784901c6de74,0xc8131bfa48122c4088,0x8f20502048dbcfe773,0xe8f869c1939cfd4ed3,0xe0ac7cb279c8082501,0x40381d1162024bcab,0xa8409840504020409,0xf308052dce8faee944,0xa6aefa6fc2a039d6c1,0xd249030102e102c6d2,0xce40d8df9034103273,0xd5b9d37e40e840e08e,0x103e103c73925455d,0x547b7f390441042104,0x653d2dddb5b956d6ff,0x600828202c7be792d,0xb432839f52090208c2,0x490327380f47bf4f7]) (by decide+kernel)
def stopd8_35:=stops 40 [0x6b00040ed60007e4ed,0x115f498003b5800d47,0x7991802bc334015e01,0x57dc0078cf001925,0x8cf0064a57dc0047dc,0xf1da1c6008f0e3007,0x6003c76803c28ed040,0xed4000f1da00f183b7,0x223b401e2077803d30,0x19a00f1da01115a00f,0xb4c8c01e3b4334015a,0x19b7001e3b401e0c93,0x78cd0078c94edb800f,0xe2076b20078ed0e300,0xa400f1da00f6a3b401,0xd810e00eb6410e00eb,0x4010e00eb0870060eb,0x870130eb]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 295 1013 [0x28da8b240d0274058f,0x88206cb10083390305,0xab9641294adf91e520,0x904e104c3597f2dd23,0x541052105009dc17e4,0xacdacfb9f2e6952910,0x9b4d7cf572c82c2920,0x690044b94920b4271,0xa20c020bc964170278,0x22f1e268cfadaeb5b,0x20831251cb413c4119,0x6a1068106671552c83,0xc976da94b6cac790,0x8ca10d9a352f42a22,0xe41b841b128e5c09e4,0x4188417041485fcbc,0x4bf20e420e0475641b,0x820b420982fc83a25a,0x92f3ca513cc20dc20c,0xb56415041e841e041d,0x829641384ca40cd2a6,0x790804b20fc20f813d,0x900810665d88394a5c,0x796420841c841c08f2,0x210c21082fd6e67a4,0xd7297e8eac84509211,0x42105fca423842308e,0x5fef94425042484240,0x909612397827c02330,0x42704268426042105f,0x70bfb7f1d4427827c8,0x4021082473004fa046,0x8841e041d9cf94a521,0x6b564261cf96429042,0xf029642184ca40cd5a,0x776a20082150214c13,0x1ad5b354b213421109,0x98827e823404863ca5,0x8010ae10ac10aa4a3,0xbc54b200c29777ac79,0xd9af5a65109c108a4b,0x2c048e6409fc08d210,0x40218a3ae2cca23604,0x89642c862154212c06,0x9442d8ee7fd11b8216,0x85c25f395f79ecfebf,0x28518fe5a885d05090,0]) (by decide+kernel)
def stopd8_36:=stops 40 [0x6800c88efa410e00eb,0xf1da0035e3bc006447,0x2bc015e00fccaf001a,0xcaf3f50057800b92bc,0x18e9040031d600fd,0xe0030a3a4006147582,0xc77800c60efd80031d,0x1881d60034c3bd0000,0x40064475800da8eb00,0xd6a560031d6003223a,0xc75800d78e9001af1,0x7275857800c75803f3,0xee759fa800c75800c1,0x63ad9000c75800c7,0xa00018eb0018c1d7b0,0x1df480063ac0069875,0x200768e0400ef64380,0x3800a3bc70]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 358 2142 [0x10200cc022fd9937f6,0x730d5b6fcade21247,0xf472fe510240cc42fc,0xc8bf2475090814205b,0xacf3102c5b0cc86fd9,0x9e7a4a537eb3acd23c,0x364db13d32fd6408d0,0x79e034a3bbfce5f397,0x80fa056351f990543b,0x5fda9e56bd415080d5,0xb7918a3bbfccd36934,0x1cc34de63741d0ede7,0x6a3dbc934d516b67a1,0x36f2db2acc4fc5dfe6,0xa16f77f991a8f6a282,0xc25fa36a752dedf423,0xf59914894a0c88c440,0x824e2206819984f3cb,0xd227110382977e2dfd,0xfd0234271103c97bf9,0x9bd8ca5e21d301ce8c,0x3e81b8d8e4491ca5db,0x16c0850bf96469a2f8,0x528e0428366ed34408,0x576b7bab054435835c,0x48f6f60b84d248196d,0x10a17e69a69ab6862,0xb5d713423b08e68812,0x86fc92451edeefb236,0xc4a44b89a251271102,0x60740df9238dbc91c9,0xab8ba11dcb7922058b,0x5284a4494765df1b5b,0x7403a4fa549aefb3c5,0xf66ce12d13b10e980e,0x888187d11ec245135d,0x18173c90c41811a118,0xc26a220680c0e23e84,0x110386fed60469cf26,0x2079dfce9719458f33,0xaa88fe100fa71946a2,0xbcd71142401b56d974,0x3e240599ce469246aa,0xbfd71d42408e1bfa4f,0x3694480b325234c24e,0x24e8a43c9d7d]) (by decide+kernel)
def stopd8_37:=stops 40 [0x39f60e00738e0028ed,0x7003bcfe4015e38018,0x7003bc7000c93bc6fc,0x8e0040e71c0261de80,0x57d21c00e734d0057,0x43801ce00ff4af3fb0,0x9c70200728e0400e76,0xe71c0051ca3800a3,0x24e71bf1c00e71c7f2,0xe71c014b4e71c003,0xa68039c7009873a01c,0x806a39c7000b939c71,0x801fe9ce7f63801ce3,0x800519cec800519ce3,0x28c51ce0800519ca0,0x519ce0028c51ca0,0x28f51ce0028e61ce8,0xda1960801dec8015e0,0x1960801]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 261 2230 [0xd09047d27230823042,0x9de208046192af75c4,0x8c608c539fcf648c40,0xe8232030841a118e38,0x7d0ef1044706687d03,0x6bfbe56460052b5920,0x7a1dcfe2aa501e8959,0x7fd55f2b89a948c900,0xc8cc25919670944650,0xe9c0e7867ef0752e3,0x4ff6c4e45e84f64e81,0xfa33f65919a332d2,0x8cf3ea39388fe119c,0xa8c06c85b07d4948d0,0x44249f8fa120002cc0,0xd400b308d325234823,0x8d808d708d608d508,0x846d846d1f51c9c8d9,0x46a0493f1d42408059,0x46f846f046e846e0,0x38da02ccfa47088e47,0x11a801665bc8e208d4,0x32848200b33e9391c6,0x7a39ecbbc0c70927e,0x902354e2e841208c30,0x8e388c608e539fcf23,0x11ce11cc11a6041a11,0x92f3c0a52591d211d0,0x580294e2a84131c19a,0x802cc65de4ed238823,0x16841408eb259ff23a,0xa4b8f23b423b0235ce,0x93bbdc4e46c1c25082,0xc0e9c0e7827fa47714,0xf2334238023647b234,0x25551fe91de00fa32e,0x1e25237f41b516c8f0,0x948f316c5d1fe91e41,0x48f13e91e811e20dfd,0x9020b07fc5c8f12dff,0x7bbf105cc7ca47a847,0x7c847c12f391ee11ec,0x4a47d04]) (by decide+kernel)
def stopd8_38:=stops 40 [0xcb0060ef0cb0028ed,0x2bc03b295e0126caf,0x29e76820029e77bb38,0xf30778014f14768200,0x734af0055e578014,0x1da093003bc52c015e,0x3077a60028ed04980,0x4c03519e8130033d30,0xcaf0021657d24c00cf,0x590200778858dec842,0xef640051dac81003b,0x40ef3ff0057b2006,0x5e004f4af0930057b2,0x50057892802bcac401,0x41002c76820058ef0b,0x8cf0060b1de005163b,0x2c77800892c67a0005,16]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 177 2299 [0xca5294bcf2883063cd,0x5facb24b5cbcc3e425,0x1f2928b2365379e536,0x57d1e54ccb35022498,0x622afb98d58db895b4,0xc0c325f67bff3224a0,0x406fc2d026abe46f86,0x9508c276d2f3d24c2a,0x4b0c112d0e66ca44c4,0xa06de954349d07e162,0x2480224c81e70c9d10,0x9d9287cc09341d01f4,0x32699449b19e615280,0xec8d5fe1f381530c90,0xbe794da46d024e5b95,0x8938054e03ec4fea15,0x34d12742a0ca69a366,0x13faff0729a24f1e12,0x9815fe1f4074b02107,0x1a6dac225081f4809d,0x4918873e03b1988944,0xb407821541]) (by decide+kernel)
def stopd8_39:=stops 40 [0x780d458cf0990058cf,0x1bc004f9633e9002c6,0xc00e795e00accaf271,0x83b4100b0778a8802b,0xb060ef016051da0805,0x3bc9002bc902007780,0x699de90015e90100,0x1de03015ed0015e08,0xe004dcaf8c00af8c08,0xed040051d20800849d,0x3b41003076ec0400,0x261da801003b430c1,0x20040eb0400224ed04,0x410009f3be90200778,0x111da48015a481003b,0x400ed04009fced040,0x100b47682001a676a4,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 393 1189 [0x17f9795f4b9925811d,0x60401e5fe7492d0924,0x249301ac92f092e199,0x2473533297758f24c4,0x4a499049792f3925c3,0x43696951d592621260,0xd2dfde14b6499847b0,0x704a8ece49a849a04,0x77d52b647b84370df9,0xe055909bff12663fd5,0x49c049b9b49361ac73,0x127637e49d049c9492,0x15927c127a1278116a,0x6dae5233ccfec2c933,0x839080519e924fccfc,0x710de67f58d128078,0x3921ecfc6c8f025234,0x5565cfdd9fb5924a08,0x45a845984381f48062,0xa7e923238967c2ad04,0xa4038ac9fbe2508949,0x5bf92340b22d021c4f,0xdfe5c792860ab837f9,0x3e5a49e7ce4a284a21,0x24d0d49473ef3928c6,0x8d408b608262524d8,0x3f055d04ab093f08f1,0x708723e926e4aae3c7,0xa4a484a412fd979c8b,0xe612702b252c2528f,0xa61ce5246c16491701,0x7f209cb1272126a6a4,0x3810411e411ae10e83,0x7401ac5601bf929a7,0x99494e39c6c91c0901,0x89292a073929e37fa4,0xaf9c9533bf92a44a4a,0x550236021d4efe49d0,0x5579c86a3eb7f25542,0x751245c9b480a093e2,0xf3929e7d2474b57b57,0x6254767c7f392ac4b2,0x255c23e021d86fc84,0xb06ff3f255c2564256,0x24d824d01d08158812,0x12ba12b812b612b46d,0x117812c07392be12bc,0xc811f412c612c412c2,0x2308ece492cc12ca12,0xb212b011f210ee37e4,0xb3848e860ac6095a12,0x4b584b504b484b404,0x105217eb79fa3ca4b6,0x847564b78492dc12da,0x70082606cbf211c211,0x4ab8cff4971368a949,0x25cc25c8211c164ac0,0xb43887833f25d425d0,0x9f8393025704799291,0x48704bb825884bb04,0x92f667e4bd04bc84bc,0xc12fa4a4be0d625792,0x12fe559402d99f92f,0xb08790959159302130,0x91f090d06c8d]) (by decide+kernel)
def stopd8_40:=stops 40 [0x3b4100c076b40400ed,0xb9db181003b4120080,0x81d20800849da08009,0x13e76d20400ed0400,0xaf1210057e20057820,0x28c1da34a00af9c00,0x801530ed0c30028ed0,0xa3b71002b71001476,0xa3b401118a3b44840,0x51da34a0051db380,0x2827ceda40051da696,0xbc020195e00bfcaf00,0x60ef0056a578ea802,0xbeb003077fa0057fa0,0x183bc00ec983beb002,0x1b200c1df08015f080,0x77802b72bc364015e,0xca803]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 356 2394 [0x804f514147057d2955,0x7d75172d89627ed425,0xa13084a49306739304,0x1c144ac9860847e930,0x1951c9871d44592505,0x93869bf92e04a6dbfe,0xd82620c711ff4c7fc4,0x30cd7ed42598dfe525,0x4c504c493e236ee36a,0x4a4c684c604c584c18,0xaefe4adbfd07bf931c,0x1edfc990098f3fc4e1,0x5b02598e7ce79d7d97,0x497c097a0a1a44ea52,0x5c3fc98a09821dc67c,0x26449498306c4b41d4,0x3f5fa51c145ff3e3e5,0xd9ed49930c44992259,0xafa92573b326509602,0x996099509fa2828df,0xe4978fd95defce84b7,0xa71330132e63ff1aef,0xce4c99f420f0999131,0xbab1fdfc9ea37ab5fb,0xda376899a0c44bfe7f,0x3099c099b09ca4e2be,0x746089b945fdbf9c07,0x4cf04ce84c335f6509,0x9766a02d84d004cf8,0x78134613441342097c,0x8dbad4bc7ef3933409,0x7a134a13481394e276,0xbbf924d3025f1f5d09,0x2c9a72503083b8ffa2,0x593504ba88321375cf,0xaa36abe93524bceafa,0xaa259441a31e4f3f89,0x31c499a979eac9ab09,0x265c269da0c41b0337,0x498a01e848eb9f2dff,0xfb0da19c12f89aa314,0x826b426b001e810700,0xa09980b46524d9a26b,0xdc2ded5fbc1ca2c9a,0xd0420135e7affd24ca,0x2f457d5903a72454a9,0xb0006f3c1921280de1,0x6713321588b6b3bb49,0x6c495c4d58e97c2fdf,0xd599fd107406a952b2,0xd8afa6cd13642434a8,0x2441e03ed3ef9925a8,0x9b125fb4b8a4656f1,0x6cc2713fe21000c41f,0x136a4a744212526d02,0x136c]) (by decide+kernel)
def stopd8_41:=stops 40 [0x78031a8ef0990060ef,0x8c4af0130af2dd005,0x57801292bcd14015e0,0x40057a00040ef0014a,0xaf253005780dc57d,0x95c802bc7f4015e466,0x570a9802bc0109877,0x75c015e008d4ae1530,0xaf005be578a6802bc,0x58802bc020295e4020,0x15e50600af3c300578,0x9a2578cf802bd01c0,0x2bcd1c015e006a4af0,0x7600af16500578c680,0x579578c2bc87c015e5,0x9861de29630af1cd18,4]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 209 2487 [0x8f397bffbbf294819d,0xd39c08e0eca4c6a5ec,0x810883368eea57280d,0xdaa209d9ed49d71165,0xaf95cfa96a89075059,0x4685129a537f4d6ac6,0x600ce46ffeb015a18f,0x8d279c94a2daa76a16,0xc3cfe3d29c6a06950d,0xa442964a60ab9f5225,0x4231c19d006087fcf6,0x4f3f18ca4c517547fc,0x22ce021218f96c0d52,0xe9dfcebb7c7c1381c2,0x3c79a510943a5ba22c,0xa93152fdaca1d48cf8,0xa9642d01e109c1b297,0x9e31e7359278479c9a,0xe991680f6bcfcc4271,0xfdfe53b2fc77bfe726,0x49aaf0b66098a1d1f,0xf4402d4969ed2db52f,0x8f9a03449728b6c730,0x3bdfca4cd787ffdfd2,0xf7e696510a03a03e9e,0x56d5abe46b20c92555,0x66924cc2b7aab22798,0x11a3]) (by decide+kernel)
def stopd8_42:=stops 40 [0x3bd30a1876824c30ed,0x30ef4098619e98c0c,0x4930c33d30cd467a62,0x1dac810c3bd913895f,0x81877b21430ed64086,0xd91018779ff8c2bd91,0x30af13d18578498c2b,0x85a8c2bc494615e562,0x1da086163b410c2c77,0xc2c67981858ef1430b,0x6163bc22461633d00,0x19a8b19e13230b19e4,0x784f8c2c67d21858cf,0x4615e39e30af2b3185,0x56061da0ac0c3bc54,0x3bec181877d81430ed,0x830af480861df6080c,4]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 183 2513 [0xcd81234d25ad580ab2,0x5f06e3a5412558b2f7,0x20eda127131b690d05,0xd49d8aca6502afa868,0x18e66ab22655d1db2b,0xd10d9c0caca2b69517,0xb006ac09e0c7552009,0x68125b72bbb2359202,0x9aaf9340adeaac89e3,0x560ac8559a681580d,0x1406e565ef9b42469a,0xa4204f1413a4b74103,0x20ec5620560468dbdd,0xaff323b660d859fa78,0xc8c0628af8d939822e,0x56477513b2bd4efa57,0xa0674eea3be889aa21,0x9eab5b3945ab00d8ed,0x583e4799dac6c96d9c,0x733b5cb255]) (by decide+kernel)
def stopd8_43:=stops 40 [0xaf6830af041a630ef,0x7c61857c60430efc03,0xe90421230ef1826e5,0xc0c3b7602187682143,0x861da1860861da08,0x820891876821930ed4,0x1df4810c3bc1101875,0x1da089fc61da0827c6,0x30ed041a630ed48086,0xb00c3b5a02187682b4,0x8c0861da0900461da0,0x421230ed04304dced,0x3b69021876822030e9,0x18578908c2bc104f8c,0x68a3030ed1a51857ce,0x3b450c98768618a187,0x3b488c50c3b448450c,0x34a2861db3850c]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 275 1471 [0xa389cc19f11beaa667,0x7cccfbeab96cf8b93c,0xbf6f989e605939a4b6,0x2fcfacbe6d4c4fe0ad,0xeb2f8b822a4fd04fe8,0x4ff82eb64ff1f559be,0xab279c164e70365000,0xd0139e5b9f554a0139,0x2df1b6b96a94040d93,0xcf9940a2b2810d4a03,0x81cb7e5b5cbaaa5030,0x35a8b9bef32820d552,0xa0309e92c4e81e957f,0xfea5048aeaaf98a080,0xfd9c5ca0a150508672,0xd527e872b25f8282cc,0x13b60d94180b863393,0x2033941e33941c141a,0xcd9e525d4565088a94,0xa03650985090af834,0xa42d8b860b841beaa5,0xa163517285427ac713,0x93fe335b285cfaac6c,0x427b0164e983650c0a,0xedfedf54a0119f3286,0xd93da13a82a2e28ac9,0x8142c1436143413b60,0x5030cca1e15943a143,0xaa50f96f8db5cb6faa,0x41e2ba8bfde651012f,0x213dc13b813aa14221,0x87f94401436142a13f,0x4420b8c0d93de13ac3,0x460d8b94441250b0a9,0x121dfebee797c5d594,0xbe4fe9e172437dd4c5,0xc63a5128cfeea6d59c,0x9fdd4c51385130cf9c,0x672f94500b94189fd1,6]) (by decide+kernel)
def stopd8_44:=stops 40 [0x6d21430ed34b1430ed,0xaf40318578a09f187,0x8c0c3bc615a95e3aa3,0x5e3b26061df58615f5,0x4615e1b26061df0861,0xca9818778c2b72bc36,0xcc0cd47784c9818778,0x30af231185796e8c2b,0x8080c3bc294615e68a,0xcc615fb8615f50615e,0xaf2b918578fe8c2bc8,0x68c2bc75c615e2a630,0x185be578449018778a,0xc2bd014615e40230af,0x80e30af28318578588,0x8578d48c2bc67c615e,0x31a30af3471]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 172 2601 [0xcafdd7bf23738b9d17,0xfde6945ab34bfa8b9b,0x3581ce2b0824f5ff97,0xbf7d9ca1591167599,0xe634a2e10a4f7d666f,0xcc232a8999f96ae22e,0x66666271333a63a603,0xe5710278f739964759,0x8d68fadcfa92b8958c,0x886df20913cc376fbd,0xf2f91883e773ea36cf,0x91f04de2d8be8d78b3,0x7fe9663aae2cf53ae5,0xabf8abfe76a5a91b9f,0x962eae201109842b23,0x2e78e3a3fcc77bff1d,0xf4036ac1177d1f2be,0xc3fcc4a22fe1320373,0x5ccf62aff9]) (by decide+kernel)
def stopd8_45:=stops 40 [0xc2bcaec615e2ca30af,0xfd4bc517aed23f90f8,0xd3c117e6d260bf76b1,0x47f34f145e9a7822f4,0xf3cf045fa98822f5db,0x29428f99580bf6928b,0xfa0a5183f7602947e8,0x207d829530fd400a51,0x202947e9e7822f414a,0xfd680a51fa0a55a3f5,0x373f6302947e829580,0x3a517e0a5103e414a1,0x1faede28bd9428c1fb,0xc4c17e3ab28bf9d285,0x6e2fea4a2fe14a2fdd,0x39a60bf4d91fe5]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 116 1493 [0x9ade2eacc74e818c4b,0x9593be99515698ecdc,0x16afeaa5cf74a343ed,0x5c7adebc62f3fd28d4,0x46e146c2a4feebe626,0xdaab6c760398ecfc59,0x251c84efa694a381ec,0x7af18adffe946a595d,0x727327f4a3715971eb,0x5f4a340df4a340be94,0x8bce51a8d7d7db03fa,0x441cf9d4c5e7a76f1,0x3b019474735fc9c72c,10]) (by decide+kernel)
def stopd8_46:=stops 40 [0xa2f452c117a29608bf,0x7c7ac5f643d64f8a58,0x28dd640931bac81263,0x931037d926306fb24c,0x5fa613d27c24d313ec,0xfd2262fc57c7f15f04,0x1812637d3602fda262,0x98dd0498c1fb19313f,0x812637c126207da004,0xfa901263f457c117b4,0xc07eb40498fd049ad1,0x49881f318126374126,0xfe926146ed20498dd0,0xf59317e3d23f8f4982,0x313e1b298c1bf09317,0x305293e98c6a37c365,1]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 252 2504 [0xc74ca3d0a3c29e50ee,0x3a78ca3f0a3e29972e,0x4841482148033aec92,0x4c99480148814867d9,0x8e148c148a1329043b,0xb14861d065211f5d14,0x920291c3a52305221e,0xde9e32799754f8f9d2,0x1e96e4cdd3c646557a,0xdc0fc9ec6525052485,0x4787dc09d169496130,0xc29e2b8bf0a28f4a79,0x98f1d3c592b8acf8a4,0xa500a4f0a4e29e526,0xd4c082318a2c95ca51,0xa5331934f29482336a,0x20220d7e9eae52a14c,0xabf4ae69f1fa652996,0xa560a550a3f31d3233,0x2e2960fb94ae639b24,0x53dc52d0522852c84f,0x147c7dd5ca5c1694b6,0x294ba38a9ffa5147e,0xa500a600a5f29e52f,0x6207fe718a2c95ca61,0x29142342bf5aa7fdca,0xa5e0524a643194c62d,0x453ca5721ca660a650,0x94c814ba148c14d94b,0x7bf4fb72978fde89c2,0x672991a35eb7afe695,0x7fb293828e824a680a,0xe7f9d293c29a40848b,0x85633e28ec28e89737,0x37e9e29be52814f710,0xa523c294d414a27d83,56]) (by decide+kernel)
def stopd8_47:=stops 40 [0xdc4fd44c4fa04c40df,0xfb20458dd4c5be4fa6,0x2c4f8499627d9102c6,0xcbf6580bf64d0bf13d,0xd902307e99b8fe08cd,0xd2fc24c1176c81103e,0x53822bd936046f8213,0xfac815a3f5924047e8,0x45eb20580fd64d011,0x640881f208cdcbd185,0x7a12608b96412608f9,0x971bac9b02374109e9,0x4e08ad6414e08ed640,0x4509e97ac810e39da1,0x22fc29c515ac9b0a37,0x17ea663fa99982fd94,0x24cc]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 318 2667 [0x80ad318a4622044056,0x97de9e324e966adbf5,0x1b6441f3a993b62120,0x1252967a701820a02f,0xd1087ec68a4e9e4935,0xfe04e9c83c9b852009,0x4556687dd655596d22,0x81e40c5270b2e4e93e,0x49fd87cebdd95ea5b4,0x1e4c53bccb687cb5fe,0xa0e0499d17928f9204,0x8e15502f859d30eaa1,0x8408a8f21b093db4ea,0x72c7217adebac4103b,0x392d5ce857bd6e5b66,0x8bc9013a03c89b9590,0x4b8846d0eaab2da6f5,0x4bed5a1d591a0f2b0b,0xaceb2793dfe2c68961,0xcf547376ada69c5202,0x4c15132a41e44cb18b,0x43c87f828a24cb896b,0xa78c3975f334d07885,0x81889a8a989a0f2262,0x531a512f2989a078bc,0xb09bd6f4944b445a72,0x312d1351141fc1e48d,0x4cc69e7cc661083a12,0x70d8452621c08af4ac,0xa38bca1d89f8f303b8,0x28f4103b8291311179,0x1c5d693bcd8321149d,0x4467fb89d6dfb45e61,0x5dc90314ed20d9ab35,0x1e4aa27]) (by decide+kernel)
def stopd8_48:=stops 40 [0xc7f0a73057b26c60df,0x644171bec9b1037d38,0xde14e40af6414e40ef,0x32bd906797ec880e39,0x932fc24c71caf0a709,0xfb609327c33c7f0cf0,0x713d2bddcc7f0935c4,0x9f7751fc4f471caf0a,0x1252fc4f5713ed84f4,0x92a9a97e45a58bf0b5,0x2d2fdddc7f125305f8,0x2d41163f48b47f1252,0x1ff2c5f85a8ff963fc,0x42d4117e16a13258df,0xe4bf0b5145e85a822f,0x7fcbf0b577b2fc2d5d,0x2d48b4bf1ff1fc2d4]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 240 2676 [0x1c5e17a94f21d2a802,0x1e74a7a055baf3caa1,0x37b952414f6084a910,0x8054a01fb152607f9f,0xa5429f0e760f807c07,0x3dc54b874a9603f62,0x4815301d40954a1548,0x5361d54aa50a990e95,0x17f5928907819638e9,0x30a9c0a7d102b624bd,0x4c013a01121de6ecaa,0x74aa60a9d0e954e15,0x793a740f00c553854f,0x3e55410e2fbc53a0fa,0x39062bd6795527be1c,0xec06521c5a4aab0aaa,0x87f974395505a1e9e6,0x8eac1f9b3b872ab067,0xb8a55caad0065096a5,0xe1fac52ac02abc872a,0x3ec5f7955043cff77b,0xd2c554f715647bcab1,0xb50ab41c55990eae4a,0xa1ddb40d90524ab60a,0x5c0e572adc1494a586,0x6c82933655d055c85,0x749274b05438a48b0e,0xd2e7bbb97afe2d2aef,0xb804115ddf62b3ae9f,0x4a493b9db2cfaff4ab,0x952bf50f6872ab0036,0xd90aac006521e7ff24,0x1043b73d933fe6cec0,0x872ab00]) (by decide+kernel)
def stopd8_49:=stops 40 [0x637c544b13e39e589f,0x1458dd0560b1ba0ac1,0xf6081637ec182c6fd8,0x458ff11d1fc474117,0x2c5fb42c5fa42c5fa4,0x1182c7e821092c6fe0,0x608224b1ba80116374,0xfd0413e58df0440b1f,0x297a23a08bd11d0458,0x1163f4129a963f4127,0xb40458fd0568b1fa90,0x1bb181163741602c7e,0x58dd0440b1f208424b,0xf2c6e8209f2c6ed204,0xfc7147f1c5305f8a09,0x60b1ff58b17f58c163,0x1953058df8458bf84]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 378 2747 [0x44c425ea24c5f71fb2,0x3e01b798833bea3ee2,0x5ef78a05b04f69a95e,0xe93642ae05b06cd34b,0x5e9fcc7e99b02d8166,0x2240411c0fc1ea6cb5,0x7ce05da1870274eb3b,0xdba69e99f2b8bd46d5,0xe1fc604e84cdabc3b8,0x30fcdc3abf99570e4a,0xe28b4abd859b74d3d6,0x18a4943ab94deb0e4a,0x8205c70e2cdda6a6b,0x2b87aae46e535156e4,0x5787257a480ae08520,0xc70535950fb79ebe1f,0x8ab4ec55c525700986,0x9aea17b0e55e3e69b8,0xb3b34a455c0b60538a,0x9016c0af480b63ac59,0x31f15ed205b0ae4af4,0xbde12d17b457777897,0xbd5bf62aee21459d90,0xa689e8a78c3abb6d42,0x5ef05ee1caf68b49d8,0x287027424eaa6d6a6c,0x4d8b570e6abe31499b,0xda6e2b18a4958c3ab9,0xfe0571c8b8e1c3e2ce,0x94dbd0be275abb0568,0xc85e485202b87a429d,0xf8f3d0f849455e1c95,0x9e14ddd2bc8698707e,0x8a013087e02863be24,0x2872255c8efa6ea9dc,0x5fd5c0963df4e1d5c5,0x345f7bd5dbca17dfdb,0x279d37b4b6973102d0,0xa7812c01fa5205a086,0x9008259c10896f2f57,0x4d7f7012c72863eba4,0xbb8b3e5e7f8329feae,0xa10b087f33b55c3ba8,0x3b4db2ae862e3d29be,0x18055cebb9161e7fe]) (by decide+kernel)
def stopd8_50:=stops 40 [0xbe14a589f0993058df,0xdc589fa8589f4040b1,0x627c75cb13e2a6589f,0xd2c4f844902c6f8a69,0x7c2c4b13e402589f77,0x2589f19f2c4f941962,0xfbbf9627c634b13e35,0xc08fe43e589f1652c4,0x17e39eb89f1cf305fb,0x51145e8a8822f45441,0x2b4105e95e2a2b89f1,0x7a60af0bd1456820bd,0x3f8d3822fc2f4815e1,0x1fb63017ed2c17e34e,0x85c6f82b040fb0560c,0x1202b07e8d3822f415]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 220 2790 [0x90fb9147d4cbec819d,0x682e324510f902005b,0x815c1ef4e0d6dfac05,0x40ae29db0400309a2,0x1845f380c1298b4ed9,0xb71a589f34e1d00bc1,0xaa70ebce14852f3854,0x2c402210f887ed344f,0xdbd8c39df1dfb79115,0xcd3855e17d03a4bc8f,0x2f102879a1da5c30e7,0x3e2b6dc1a77ac2f87c,0x39d041cc67410721c5,0xb389ef428bea13e69c,0x15594fafc2f547e4a9,0xb06f5f3472c64693da,0x3af5b7e3a646d3c62f,0x4c9ce1dbe17cf245f7,0x6e701f7dd37083d79f,0x82aed932c78c988583,0xe82acb92172157b62e,0xd164ea2c879f3afd9e,0x4e1471a0d4e656ff14,0x8b371f59787193c993,0x13dd0b3b80ab3940]) (by decide+kernel)
def stopd8_51:=stops 40 [0x3f5a02b07e82b168fd,0xb8dd056081f20ac60,0x9e9982fec0a5c6e82b,0x6171bf0ac17e7a63f,0x2fd20d597e9034cbfb,0x202147ca41092fe324,0xa812023f520217f3f5,0xe902cc11de9010449f,0x3fd2021873bc2cc115,0x811fd204097e9012e,0x72bd205995e902ccbf,0x9036cbf484f65fa418,0x9f2fe9242fd207597e,0x67ca45c5fb6485fa40,0xa3fa0041a67e82141a,0x68fed1717ed9a17e4e,8]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 299 2819 [0x7ca84593d72d177f8b,0x858a5a157929127c15,0xa1e7ca841fc15721e4,0x6a2f3408864450ca27,0x683a167b72f6b0d327,0xee66757e3b3b26b79d,0x798f97b9c7779f147f,0xa9c9ae4095057a7791,0x32bb2d97ea6d244f43,0x4fe45fbe3d4b936df7,0x728af7902d802acb1a,0xab95c2760481749f61,0x528ef5581201dfa5fb,0xeb55ca4f1641608120,0xf0d59db73f7554336c,0xf01ac724d6bd773b49,0x8253f55977b1f9234d,0xa55d4acfabcee6901f,0x9c9f74dc7ab132a91a,0x24097cf59fcc1dab5,0xb899fee760480ce44f,0xfadfde048174970fa1,0xfb07df7566d5812033,0x261ba9fb9d72aceb4b,0x5d40ab816e7dfdd6a1,0xd73dc354ef902547bf,0xbc812a7dc57bd64ef1,0xc36fb7ad59dc75a81d,0x43d9e7ee58c5b72b4,0x89db2aab69395fb8c0,0xfc813a5b8c0217f313,0x10f9c7a7567d8]) (by decide+kernel)
def stopd8_52:=stops 40 [0x5628f9c0b8bf6d80bf,0x8624bf40086acfd043,0xff19b0237c107297e0,0x8ff19b13e20a3f8728,0xe088bcbf044e65f93b,0x59f33811720842571b,0x10ec97a0ab17a08507,0x307e86c822f61022e4,0x24117a08c2e3f5b02,0x8bd046865c8240b2f5,0x25392f4129b97a7de0,0x1f27e208bd2c3045e8,0xd2f4b74117a085fc8,0xa0889cbd044625c824,0x59fa801103e4105297,0xd811ba0b717a80107,4]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 301 2846 [0x6e42d5955442f6cdef,0x822edbef6e983fab3,0xa8bcf858a6234fc6ac,0x9d7dbff1989f858a8f,0xe56dd28f17cedffe15,0xcf8038c91e6952474e,0x6b79a6ee578581766a,0x8c455c5a64ed8f547c,0xc860a39245a4ed376e,0x3ba925ad5dbad228a5,0xd68d58fcab759f22d3,0xe6df89a742d24a56ec,0x8fc814210a49732568,0x786b4ea2972e792565,0x7896946dd1ed49652b,0x7d3c948fe4d359af8e,0x90ab247f253629bd49,0x216acbaa21621230ab,0x47e4ec5e6c19bc0933,0x2b7547e51f9f3cbd67,0xf3300e62398ef9a5ef,0xcf347e5533d1848323,0x2a89738d34a7a6b9c7,0x6ffc7c8b14a9e28c26,0x705472e65abd185c27,0xa07e2b622ce8ae426,0xd627452714f657dd43,0x28f345d4b7f8af7527,0xef10f9d549d52af757,0x52e5eaa6f241d7d836,0xe7524547f230b84e57,0xfa88a76d27b5abe34e,0x2082c630c0f7279bc,0x20eac1c6ac075]) (by decide+kernel)
def stopd8_53:=stops 40 [0xcbd044665ea004b8dd,0x21532f47f411720903,0x1f229a08bd0446a5e8,0x1f60822571ba082248,0x4b63f8220b8fb6c088,0x46f821a92fc11a897e,0x45ae5f821652fe9360,0x2fc104fae37c5e47f0,0x9208bf0415a5f91c82,0xecbf229045f8e48fe3,0x99f822fc104a97e088,0xd822fc4e4117667e3f,0x7af0608bd257045a96,0x32f52020d33f5213f9,0x4047ea4043567ea40d,0xd2023f52021093f632,0x12020813f43d]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 250 2885 [0xc9d6f727abe4082085,0xb06df5603a81041230,0xc0bb29a814f9d3b920,0x8a7f4f951de797bcd1,0xa38c341720558f8d36,0xe74e225c816c113179,0x9034a150c34724ae2b,0x9b7c80a506b9009071,0x81d7ccfada56540882,0x77810fd3af95a5f313,0x8fd84d4bd470738f2a,0x7eb535a8faf228b4f2,0xab947c9db1ea8e779a,0xa5169f8a47d32f47e9,0x1edcd3262805522484,0x63b6947d4a9f251fd5,0x8f199c3a13d15ace2d,0xf251f276d51ced5a65,0x8dd6b16f1db4a3ea42,0x614e9239d14d21f0a0,0xe5ae65f14904768a8e,0xade4ef937904285329,0xe7ee65676476ee4ec9,0x594d90d5f727bc751f,0x91f349fc8b8edf2e48,0x30e9cd89ef205b0055,0xbd772ce5f73463009e,0x234de463000d609]) (by decide+kernel)
def stopd8_54:=stops 40 [0xda902cc11fa08204bd,0x73b42cc115a902cc11,0x23f52027853f520218,0xb3f46152023f5213d8,0x9fe7e820db2f52020d,0x20eb3f5202207ca404,0x104f9fb492023f520,0xea404b8fd6c9011fa9,0x7a4ea08bd275041a67,0x1a67eda0d32f540411,0x1a67e820d3207cc604,0x11e08bd0474e56d204,0x47e8226127423c113a,0x881e20ad2e3f5b02b,0xd6cd011fa59a08bd68,0x1cbd0421a5eb404b8f,0xd81603f4b3c117a09e,0xf1208bd058171fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 422 1584 [0xfb8e4944526ab8b1f9,0xad40a590a0c1525dc1,0x9eceacecb690b6831c,0x3b2dac7a5b19b4b6a0,0xcb6c23ee024067cfe5,0xe2db467940900b0919,0x79f72db82d902d807a,0x604812ca5b8004805b,0x8ef492310240e68e7,0x396e216b84a5850048,0xfbaa5858e5604819fb,0xcc2dc8eb2d942d8467,0x7a0480e56e2dd0672d,0x85b304f5f2e17eecf6,0xe29716b659c5bb05ba,0xac2ddc14b750b720b6,0xddf7e7eece5bc04f02,0xe0b283425e0575aace,0x16f20a5b985b79496c,0xec02dc02d8179716f4,0x825e421157fbbdeb2d,0xdf002dc2d7c2c08283,0xfa0b2d742df415ead2,0x8e5bc8f4b7e19dc295,0x78a92f40fde16b273,0xb19cb590ad50a5a1c5,0xe65ba05b89b4b700b6,0x6f816f41518125bb0e,0xb8139717002a5bf9c9,0x70617040a3fddcbd54,0xfa38b850b843eea9d9,0xc2da0dbc970c7dd596,0x72e2dfc2a382e202e1,0x49eb559712639d9704,0x70617000a5b483199b,0x3d087942012f6736b1,0xcb8b05265c5028b3b0,0x8c318bcc7cb5839c74,0x885c58a96b2730fe4b,0xe2f250884be05ac856,0x4825fce6def793be68,0x2f9bfcb0305297028,0x3f8002f9cbd565c68,0x5297028e0284c564c0,0x28502604e4b8f0b8e0,0xc885c685c80aadfbd3,0x28c57aaad2e4866765,0x51c850a8a93040fe27,0x98582056b0541852e8,0x82858260c7725ca05c,0x5cb08fe4b9526c5297,0x536972e395fbc055da,0x892e582e60a4b930a8,0x3198e1eb2e68317323,0x98fc8a04e85ca05430,0x4c00b285c564c283f9,0xd15a39738173615b21,0x3f25cf82925cf1ccb9,0xc23f9e4ba11597406,0x25d1136294c2143013,0xb2e1597402b2e8c47f,0x54485d282cba30ba40,0xcba10ba719974c0b56,0x8e77c95140bccb2f26,0x397ace]) (by decide+kernel)
def stopd8_55:=stops 40 [0xf2f5e34117a09e2cbd,0x95608bd04f225e8278,0xe63021ab3f5e4c117a,0xe5ebca822f410d5903,0x10c49fa09e64ad04f2,0x3020e53f410c497b18,0x3f6302207c820e52f6,0x2f63021053f63020eb,0x12e376336046e82105,0x113b97b19e6c11fb18,0xcbd044e65e8279d2f4,0x84903e4f2c117a088b,0x81103e41084ae37410,0x7a09044bd044171f2d,0xb045e92d822f412099,0xf410d497a08d44bd53,0x2e376936046e8231b2,0x1481]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 311 1596 [0x3988e63be697a8fcf9,0xfd58af4cf48c8fccc0,0x75023f347e79a3f261,0x8feff5a5d49ce3a7c9,0xe71975653cbaa3ac52,0xc975a53c522d682eb0,0x5e314bae2df1924dff,0x132ebcdffd62c528ff,0x5d80edff8f9162ad7,0x1cbb23997622d7a325,0x1816b60b298ce4b8e1,0x4c6143413120e9c117,0x5d99bfdead2656d029,0x152628e51e5da85da0,0x175415b607ca640a1b,0x66175e15a21518175a,0x52ee0e5e976e176c17,0x1316528fe46490bb91,0xe8e5c5d58294ca1438,0x47f232505dd8e5492e,0x299828742630e55245,0x64f2ef42ef0e4adc05,0x16dbe3f977c63192c5,0x82e582ed854bb40a8e,0xc977e0aac7f2ef02ee,0x48c987593d597805bf,0x176e123faa5da828fe,0x63802ece45576f977a,0x5e10ad1cbc10528782,0x8a4c785ae9cf22bde6,0x4e9f3471934c65a31c,0x16bc17887205b05e18,0xc1934e4bc515e99320,0x5e285e19ce32b74287,0x96fe0a5e3056f05100,0xe4c2a48e65e405e38a,0x7961794232ed82f242,0xf5970052a979a17981,0x754ecbb70b940a9339,0x89b54b813947173734,0xf0cf452ee07a8e62f3,0x2c8fcf92f40145e4bc,0x88e452f4414adf0a21,0x3fcbd2152e082b8028,0xc19c97a6172c523308,0x147faa5]) (by decide+kernel)
def stopd8_56:=stops 40 [0x22f4116b97a08594bd,0x9045e8209f5c6e8bc8,0xf4724117a082b4bd23,0x254bd044765e914822,0xe89c822e4cfc117a08,0x122b2bd4f47f2db045,0x211d327c4849f4af12,0x47f14517c4845149f1,0xf9c2ea5fce2172fcf1,0x58517b585183f45d47,0xfc764517a3b228c1fb,0x91197a43a28bd53f1,0x4245628ed14a7a5e89,0x908a27d3b48ac515a2,0x3a6289d1211d3146e8,0x8a14527448450a29ba,0x9c42e28fd3c5145e]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 250 2948 [0x5ea94f9a397a87240f,0xd70bd60031fe69c3f2,0xec0494758d61a7ce8b,0x2f1ce4b87098a5ec05,0x65ed1c97b2734719a4,0xbbe0ba50b9736d347e,0x115970c47cbd20bc80,0x6170e2db7d1c6670b9,0xb8173017926357697b,0x3483fc6681c497ba17,0x84c5e68ef552e60a63,0x151f997be725ef05e5,0x1798177e174c17326d,0x2179a17c023aa297a6,0x68179a38cd81724171,0xe305e002a3f32e9c2e,0x5e518c52f282f84da5,0xaf992f88960701af8c,0x325d317c0e5f205f19,0x997c817c40bec6ccbe,0x664cb053e15e017c15,0xd9dd07c7119b4f0a0e,0x28cb8cdc38df2f94f7,0x1cead675c70284f63e,0xe05085f30e37ccb65f,0x5bcbe72eabf4f5d738,0x1e65b8e0f1e5fa97d0,0x59f20f8c535d56df76,0x6a8fcf6f2fa82fa4d,0x2fce4dbdac6783681c,0xeb0be905665f605f59,0xd5ea78e8919e4c74cb,0xa005f052fb02fa8678,0xabb83995da78a81c67,0x71c1c57638cbf599e1,0x33e0b]) (by decide+kernel)
def stopd8_57:=stops 40 [0x7b385d451fa42e28bd,0x1145ea9f8a2f45d451,0xf4d44517a82628bd41,0x8a2f6936146e8d48a2,0x413eb8dd2d7145e8b2,0x2f4505697a47228bd1,0x2a28bd23b145e9148a,0x847f79f1fcb6c517a1,0x1d92fde8c7f3c717de,0x8bf541ac5fc2ac5fd6,0x87982fc656b17e1b35,0xf1553057d615530778,0x5fd630b8ffac60b4ce,0xd61552fc43c7fac21e,0xa97f58b4cafac2aa57,0x12dac5fd63d72feb1e]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 260 2850 [0xe2fb4f7d98394bc3c5,0xecbe381427bf2e33e8,0x639db797de6a5f70b6,0x36b6f3b31ae9f54be5,0x6de0fa6b45b7eb6f17,0x6fb7ea5f81adbc587d,0x20fc98516dfa97e26b,0x3985e4f9a5eabc0fcb,0x74bdaebb997add59f6,0x6fb32fccf7cbf231d9,0x7376ffad32b87cf38e,0x5b9a777df2fd4f17e8,0xa7452fdc2fd8f7bf97,0x7ea18bf219763d9dc8,0x6cfbf2d24813817ee1,0x25f99b79f77d29bee5,0x5ab24be625e7ca0d59,0xbe1ab3bc812c1be694,0xd05fc9eb17f063b96c,0xc72ff42ff02fec665f,0x6a497332ff8f32cf97,0xcd1f14cd72ac8ebd8f,0x84f7fc60005ff8fa25,0x4bf92e81be2d75b902,0x976ff81be4be2bffb,0x37c300cf7dc601060,0x97ce10bbb2fdbe2fe8,0xa0808ac0df2fff9c6f,0x1be5f4042ceb32fec5,0xcbc7492ff0b771bfe7,0xeba05f05fe86fbaded,0x6776c5]) (by decide+kernel)
def stopd8_58:=stops 40 [0xab17f5b517e13358bf,0x82fe10ec97f59717ed,0xfc366117e7ce3f9f39,0xe947f847b25f8cac22,0xcbf849da5fc23392fd,0x7f09717eda117f093b,0x7305f9ed982fcf94c1,0xfcf6c7f0d96c60df23,0xfbd38fe1b2d89f2371,0x83332fd34cc17e6063,0xf19530b8df30a125f9,0x1305f93c8fe4f260b,0x37c2c4c16ea8660bf2,0x305fbd4982fc264c2e,0x6c6351bea8a60bf283,0x7ba60bf]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 251 3076 [0x71ed6fec7270a5e3b6,0x6eace9bb4c137d5937,0xef97a1e0cdca5bb543,0xddb3007c2e1e6ff32f,0x5a10b4b7975b0f0749,0x7cb913cb8a7f9bece5,0x58a9e524a664e10b8f,0xd2e7054d980b01c81f,0xdf23188d85c7ab2617,0xb004349bf56382b1c,0xe7bd99bd53fcc61b18,0xfe4edb37a96ca27085,0xfe21816ecd924bfb39,0xf6b066ccc69d3cdea9,0x62f3f506b7c2e9f5f,0x5675f18c04e0a14783,0xd1d3c552d57ace3768,0xfd804dda14b6e9478a,0x6a8c2191e97e7567dc,0xf9668ef9683f0be459,0x258fbaffb79169ebc,0x41d32f2c5284957311,0xdf81d3678f07498ea0,0x9a68f4a29e2a672bd7,0x40e9ebcf3be065f6cc,0xb149fd34610a161772,0x8203287491a534f1d4,0x6e4818baf3c1804]) (by decide+kernel)
def stopd8_59:=stops 40 [0x15a5f91c982fcf747f,0xfd51cc17e60d24bf30,0x254c17e47660bf5471,0xc7f409205f89c982fc,0x8fe81640bf7ad1fdea,0x6a3fbd98fef623fbd7,0xbdd8fef723fbdb8fef,0x7bf1fdef47f2ad205d,0x5ba40bf7c31fdf047f,0x34817ef8e3fbe28fe,0x13902fd3c47f7c91fd,0xa14a57a798fef963f9,0xa5205f97c85295e9e,0x11fc295713ed82949f,22]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 205 2866 [0x9629ebcf703fb304c2,0x291d7eebfede4c1400,0x8397c53a63a5cf3030,0x34291e4c15009635e7,0x52e7ea07615fcedd30,0x982c6a9f373e66c40c,0x3058305c74debcc7ec,0x8d9d793182c6deacbd,0xcd1fb29fd736bc9d8b,0xf954ed9d9673b276f5,0x6ff81427b9ebe1d50a,0x9b90fd8e98301d6766,0xc1a1c2f2cb3ae60c82,0xf263064175d924c190,0x5dcaccebd9d7306cd7,0x13e6d81ae18361838,0xf0e2dfe60e9e2b1836,0x331ed5c404f0cfbc60,0x41c93cf1f6dbf39c41,0x86a1840183e1583e04,0x81aa10d70013c0d8c0,0x5c9a8d8e086c183e75,0x9aff9c6101d6098843,0x84a26c624c2211e610,0x30947d5887cd2a43e9,0xc240c2]) (by decide+kernel)
def stopd8_60:=stops 40 [0x5c6fa06c40dfa840bb,0xa87d25f896ee2fd010,0xa1e5f92f8fe4bf50bf,0xfc3b6a17f50af4bfa8,0xa3e697f50584bf0ed1,0x9fa81d65fd47cf2fe,0x7e80874bda8b89f6d5,0xb9444bf7d11fd016a9,0x9a4bf1ed1fc7b7717f,0xfee1612fd44f717fb8,0xe7d32fc62c7f18bdc5,0xb89f6db89f7d5dc5fe,0xfd004a93e802b49fdc,0xf919902fdf647f7d71,0x40f205fbee8fefb63]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 371 2490 [0x28bc31136d7d1fb6cf,0x509d7d1e57481f29b0,0x7b9a1984e184c3dcc2,0xf8307c30a00220308c,0x2df6cc1f30a430982c,0xd309c2cfc308024c24,0xb47985618546bfd635,0xb013e185a2deb30b0d,0x604a8055819e9e30b0,0xea617861704edb3f7c,0x81b40953c05584f171,0xc3136ded20559ab261,0x3fd66199eb6314c320,0x7b18a61a9a98686dda,0xf701f8775ebf7f9866,0xd833e1d1f30b4dffb6,0xc11e5751f727937a6d,0xf7ed39ecc250c22009,0x6851809f937c13e651,0x13823fee575804e853,0x58c370c360c498440,0x209d7d1e4d2f78f816,0xba4eb6fddd69b3dcc2,0x86213cc393198c3805,0x18746326faa10d47b9,0x18f730d827eb6f815a,0xc3b053098c6056861,0x86c3dcc3209eb40ad,0xdc278b6f815a137cd,0xe6e984e5be6120f73,0xe71ae98722b4f3630e,0xf7bdbf187838c3c2ef,0x3defb85e4dfd4c3d3d,0xf13564c3e00a100f1,0xdf3f67014216820ba4,0xc3f7722bd9880187e6,0x66211e75314c41354f,0x7b7b3108dbf3bdfb77,0x8c2111ef64a7e04e0e,0xeb1dcdf479842012c3,0x27f94dc1462189c11d,0x22062184984223caec,0xfcf7f5bba93c8af66,0xe0310c308cbd293f3,0x14b423503043114fb1,0xfcc403dfdb03043118,0x39093110309016f3a4,0x2782d0cd40c1011104,0x4185063fb2d1002380,0x266168a011c188a187,0x311cf188c187618520,0x220db7738f312002ec,0xea7cb262494f9da60,0x12407a6c9be6248625,0x393]) (by decide+kernel)
def stopd8_61:=stops 40 [0xfca947f30b1fdf7c7f,0x7e32bc54df84af4d51,0xc54d713e2a640bf153,0x91a902fcf247f4d71f,0xbae27c75c817679a3f,0xc2542249f14d5c4f8e,0xbf38fed8b7c9f7e51f,0x28fe402b4bf239205f,0xfe12a40bf23b205fa8,0xbf695e402fd657bf48,0x27dfbc7f2015c4f900,0xf88fe13212a4f858ae,0xf51fdfcc7f2835c4fb,0x27c2b7513e33eb89f7,0x3fc8fefee3f84aea]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 149 1736 [0x8f1038b4f56699d97,0x130312c270ce69b327,0xe1bd65938878b46393,0x74168e73b7bbff4b97,0xc50c4d35e36592d681,0xc4e2ee5a4162718649,0xc5a4963134fb24c4d0,0x3335ffb2bb428c8d7f,0xd46cb0c4f05e4aee0a,0xd6175665989e2d02e8,0x8e75fd9e6281ccbc73,0xc280bc80b4a36e92c7,0x862885e59cec5e5074,0x2f302d2ce75fd9e58f,0xf8eb32fda9df1d30a4,0xade6d0ec8de01de7df,0xff1bc01bbc3a62904,0xcb3a98a44bf2f99822,0x500b516e327ee59d7d,0x2b26299cdd4feb980b,0]) (by decide+kernel)
def stopd8_62:=stops 24 [0xfdffc7f7fd1fdfec7f,0xfa8a8fe352b89f8011,0x4a93f482b49f18d5c4,0xbc59600caf5071fe90,0x38fe2cab89f1658052,0xc25427c9f21f5c4fc0,0x7f80b1fccec7f8091f,0xf1fcf8c7f80d1fccf4,0x20447f80]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 111 3156 [0xc93b24d3c9df26b7dd,0xb3e5a4e9e7c0fd595b,0x1d01a27d8ff109bf7a,0x81a079d00905406884,0x4943a0780c9dd40da0,0x9d0494875bc9d040c0,0xbfb3f6d3ca7e5f961f,0x963ee282547eceba86,0x7aecbd6093a6f6f377,0xd7f67ed4feba856f3f,0x6f377963de281547ec,0xab3b7aeafbd6093a6f,0x19e65fe7b4501a3bc7]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0 ++ (stopd8_1 ++ stopd8_2)) ++ ((stopd8_3 ++ stopd8_4) ++ (stopd8_5 ++ stopd8_6))) ++ (((stopd8_7 ++ stopd8_8) ++ (stopd8_9 ++ stopd8_10)) ++ ((stopd8_11 ++ stopd8_12) ++ (stopd8_13 ++ stopd8_14)))) ++ ((((stopd8_15 ++ stopd8_16) ++ (stopd8_17 ++ stopd8_18)) ++ ((stopd8_19 ++ stopd8_20) ++ (stopd8_21 ++ stopd8_22))) ++ (((stopd8_23 ++ stopd8_24) ++ (stopd8_25 ++ stopd8_26)) ++ ((stopd8_27 ++ stopd8_28) ++ (stopd8_29 ++ stopd8_30))))) ++ (((((stopd8_31 ++ stopd8_32) ++ (stopd8_33 ++ stopd8_34)) ++ ((stopd8_35 ++ stopd8_36) ++ (stopd8_37 ++ stopd8_38))) ++ (((stopd8_39 ++ stopd8_40) ++ (stopd8_41 ++ stopd8_42)) ++ ((stopd8_43 ++ stopd8_44) ++ (stopd8_45 ++ stopd8_46)))) ++ ((((stopd8_47 ++ stopd8_48) ++ (stopd8_49 ++ stopd8_50)) ++ ((stopd8_51 ++ stopd8_52) ++ (stopd8_53 ++ stopd8_54))) ++ (((stopd8_55 ++ stopd8_56) ++ (stopd8_57 ++ stopd8_58)) ++ ((stopd8_59 ++ stopd8_60) ++ (stopd8_61 ++ stopd8_62))))))
theorem stop_l_8:stopL8 stop_d_8:=(LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_0 (LevelN_append stopl8_1 stopl8_2)) (LevelN_append (LevelN_append stopl8_3 stopl8_4) (LevelN_append stopl8_5 stopl8_6))) (LevelN_append (LevelN_append (LevelN_append stopl8_7 stopl8_8) (LevelN_append stopl8_9 stopl8_10)) (LevelN_append (LevelN_append stopl8_11 stopl8_12) (LevelN_append stopl8_13 stopl8_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_15 stopl8_16) (LevelN_append stopl8_17 stopl8_18)) (LevelN_append (LevelN_append stopl8_19 stopl8_20) (LevelN_append stopl8_21 stopl8_22))) (LevelN_append (LevelN_append (LevelN_append stopl8_23 stopl8_24) (LevelN_append stopl8_25 stopl8_26)) (LevelN_append (LevelN_append stopl8_27 stopl8_28) (LevelN_append stopl8_29 stopl8_30))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_31 stopl8_32) (LevelN_append stopl8_33 stopl8_34)) (LevelN_append (LevelN_append stopl8_35 stopl8_36) (LevelN_append stopl8_37 stopl8_38))) (LevelN_append (LevelN_append (LevelN_append stopl8_39 stopl8_40) (LevelN_append stopl8_41 stopl8_42)) (LevelN_append (LevelN_append stopl8_43 stopl8_44) (LevelN_append stopl8_45 stopl8_46)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stopl8_47 stopl8_48) (LevelN_append stopl8_49 stopl8_50)) (LevelN_append (LevelN_append stopl8_51 stopl8_52) (LevelN_append stopl8_53 stopl8_54))) (LevelN_append (LevelN_append (LevelN_append stopl8_55 stopl8_56) (LevelN_append stopl8_57 stopl8_58)) (LevelN_append (LevelN_append stopl8_59 stopl8_60) (LevelN_append stopl8_61 stopl8_62))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2504=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 314 314 2504 0x3fffffff 0x40000000 (ofL [0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001,0x40000001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2504) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0xf27f1fd50fe10aa8bd,0x58c7f1191fc214464b,0xf1fc7bc214bf36b1fc,0xbd0858152fe04c7f1e,0x852fc214417f10214,0x7e10a30af0010a5784,0x10a5e842d82fd90429,0xfc214817e10a28bd04,0x297e10ba8bf0990852,0x8868bf08509f2fe904,0x88a0bf0910bf8820bf,0x8830af8800af8800bf,0xffc87f8808bd8928bf,0x102fc3847f1f11bff0,0x96c42fe2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 598 314 [0x87473d734ef59379a7,0x168993a2a9cde429b9,0x51918d5cb34e74d2d3,0xc7a64c3c98f463d631,0xe4b5e2e3d76481cde4,0x5ccfad7919d446b2e1,0xc48d351903b3cf591b,0xf2cab8c5e75cd36061,0xb26f254f97a58c5351,0x675d9214cfa3792c62,0x3312a76793a2f258c5,0xf99d72a7e4dca14b92,0x51c8a3e59316bd1968,0xb5d42569b237ef0262,0xa6a27e3cd3459db4e6,0x96cd948c281e797e1f,0x9d8a28f33be9967c6c,0xb3e366355ebdf9288b,0xf6e98baeca869fd9e8,0xcaa9e0249d8f5ad675,0x19b2c64e28fcd1c793,0xa33d6b9369e9fac82a,0x9a08b4e6f5b79a89f8,0x1d1f3d6298f5a30b07,0x4ac61e2d337066d5c4,0x3f164a99de7ad43e12,0xf62f29e27e38c5e489,0x37c8e533cd3b254cc5,0xd7fb5d92c724428e6a,0x3ebcead2675244eb92,0x3de64c96394da2f46e,0xcd34f1af5dd95a8dd1,0xed1ba267923dab1cb5,0x67ca2d2d67c464d38b,0x64ffa237c58fccbf52,0x4128d352aa4528b5d7,0x5b66cb5f9cb5251311,0x7e46f3ea5369256bb2,0xa8e08f3b2496d11a6e,0x97d34a44f45247d9fa,0x973eb4e3cb3f4ca8a5,0xa2efc85cdf33a574c,0xbee7675f56b97c99cc,0x92934cf2ed764b6cd9,0x330c075e09b8a28ac8,0x4baa6296bca5754e2d,0x5e494ea2c7cc91ca9d,0x98f24a85568d3d314b,0x83a948a18a88b18e3b,0xd371d9e9d51a169c87,0x8a5ae392af42d32648,0xb246e3a84a9f94bea9,0xd2a2c71e6469c5a65a,0xcac4d4754115b17b14,0xa169ea58f4e4a3c8b4,0xc531a6799bd38b4d35,0x4a34e6f2c538a9ec62,0x85d5314596498d1c54,0x629b8a1897b4f63162,0x5169e3f5a490ba251a,0x7e9b3b381d7fd8ecbb,0x3713218af8ebf9a3c8,0x859c9471f5f0fa774e,0xfa7758e012798876c,0x104ccb3dd]) (by decide+kernel)
def stopd9_1:=stops 40 [0x2623f8428ff103acbf,0x505d97a3ea3f8d18fe,0xcaf081765f880bb2fd,0x20bb2f42ec615e002e,0x1d517f687f0bb205f8,0x831fc7dc7f1071fc4,0xa2bc3a5517e31ea8af,0x13eb1517e1d237874a,0xe7d63fac17d60feb15,0x222f848aa27c245517,0x1517e21517e69517e1,0x1515e01517ea9417e1,0x9517f29517ea8615e0,0xa8b17ec9517e9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 689 452 [0x3aab09489639325add,0x9f54c553eb964e8a65,0xc3e9cd87928d4c953a,0x8af75253285a7ab246,0xe5cd314d4d28a1ecd3,0x169eacc048d37aa1f4,0xac9a5ed10b4d9d53aa,0x90144c8b8f23028a98,0xf4a6f9359d737c2948,0x72e5028c8c75eb4d0a,0xa3d1a8c3eeec96bd9d,0xa04ad370f37ef02cf2,0x79f3b3b6ddd6ba954c,0x44130b32f83f4ac4e4,0x3b1e7ab348d92da874,0x2d9cd44cf7fe1172d1,0x78ad14c3d53f2cf8d9,0x87c3366f38c8451f99,0x17525aa9e8bd66150b,0xebfc87d9b09f8c3f5f,0xb87e049251da63d187,0xcc53155c807acc2a19,0x59accd1189bc8537e6,0x4de4baac66adb46f89,0x4d3712fa856929a4a3,0xd722e363299365c8de,0x52e481cead331b44d5,0x6755a74cc1c646ad64,0x6fcc95da5e6b95b8c5,0xaccd3559be9723790a,0xa6ecd51d8b3f5cea69,0x32e59ea366bd2fae69,0xae7964cfd726d5aceb,0x6f514b3514538ae5a0,0x6b3a4668ebd2ecb474,0xde591a9e573cecf337,0xc2463c9b2cde750288,0x52f8b8f5c8a623b4ca,0xb2226f10e07824a2c4,0x74b45266c5d11be975,0x2ae4a9e990a46f26b9,0x4468bc90a52fdba49d,0xfd11a6bb3442f2cb33,0x6316991a69a69089ac,0x7937d2eb50da37e7c9,0xd32974d196da3c8a61,0xb2555238d10a4f1e69,0xd37d2fb62b58c65b68,0x4b2371953e4de665a8,0x3f52cda78c8de4cdd1,0x31675e8c51c0b4fbd3,0xebe08a281eb937d014,0xc5fc59e68edc71c7cc,0x796899e69e838d1c58,0x96cdc194683ebcead2,0xba3bd1cd169eb9f759,0x1fb4d169185165f7ab,0xb18bcd5d6bd39a6f3a,0xf3e20776a9eea25b2f,0xdf8fa8ea44e2b22ceb,0x34d852b9a796b23aec,0x399946b2627d2ac3a1,0xb23f7a4614a202bccf,0x14b165185191197963,0x48d3616a35f7a35145,0x625e3e8728dc79d929,0x450251d35aca537c25,0xa0aa236bcceaa051cd,0xc6ac7bfe51f3117206,0xcf5653c57c5945fc67,0x8b3ed607a6b3a637c,0x448fa14c5e50ab5e5c,0x1f8f26cbd3a31675fa,0xf172c604af5329ba79,0xf4e0ea23aea7e4b026,0xcebfb8fdcd92d5c9b2,0x3a536ae5e1378a]) (by decide+kernel)
def stopd9_2:=stops 40 [0x5428bd04a8bdb0a8bf,0x5517e25aa8bf5440bf,0x5faa0eb2fd56a2fc26,0xf6ca8bf5413e5fd254,0xc197e2d668bf54b8b,0x868bf3420bb1831fcd,0x1fca0ee507f2868b72,0xc5dcd17e6848cb7517,0x9a2a92fe05c7f1771f,0x345f00345784345f,0x9a945f1a1857803457,0xec345f9ab05fb2345f,0x68bf0c3345f9a305f,0x68224bf3530bf4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 553 560 [0xbdcd394b5b2bc2d3d3,0xbb954ee0a300a2c6e2,0x630904221147e6c23c,0x584f404da3bb4c84ae,0x9028502830280027e1,0xa380a346fa828c028,0xa37769beae590a3ca7,0xb15bccd475b7a38ac8,0x25002420580d32112,0xf027b3909907768258,0x9bccb2883a3e4e9827,0x5909090c2f0f3c7169,0x851438284027c29442,0xbfa96122066fe99bbc,0xc55da77ab90a40a675,0x8c5e42911dfa297cd1,0x3cd1c4977eb90a48a7,0xa70a4ce5977eb18a42,0x2ccd732c2462eb7746,0xa54e699829439fb17c,0x8d496c25052c039d0,0x71bbae429719451811,0x327593734e14694c23,0x76f5bf89d674fc8530,0x593051c4b1596ee90c,0x29b31c29a02991d1ae,0x4f08ddfa1429d029c0,0xf21509c8540053e321,0xa8877eb18acebbbf42,0x520cebf91ebad0a8c0,0x14f814c8c854a2d461,0x522d0aa00a9c0a9846,0xaaa0a7870556055405,0x5608d9aa0a800a6865,0xac05a1578157015681,0x3548c25a0c2a6609a0,0xa05680566056405623,0x5720570056e056c056,0x7a05780a15d9c85740,0x820580057e057c6b85,0x98c2c402c302c21185,0x1834c858e058c0a162,0x80b240b2046cd504b6,0xb380b340b300b2c0b2,0x70b480b440b400b3c0,0xc0b580b540b500b4cd,0x1590b680b640b600b5,0xd6a30b6cc62b3548f9,0x7d85b87214d8cb3548,0xb803c2ac02a62e85ba,0x785be2d0b78c6c85,0xdb22e3726990b840b8,0x5c639942b3ae1711ce,0x5a054e6d9d15185c80,0xd57b9bbb21728cfd85,0x60b9c0b98fb0b7c46c,0x676e09ad75715a1741,0xbc2c802b11df0a88e7,0xa900970302a585c03,0xd63585d405d27d0b98,0x82d0b240ac86798d85,0x402a1029c19e6ef85d,0x2ca02b302ae02a802a,0x172816f016e9f42db0,0x881780177817701768,0x17a817a01798179017,0xd017c817c017b817b0,0x17f017e817e017d817,0xcb02b43985466aefb2,0xff1ac5fbf0b846a282,0x66015a9cddf675c6c2,0x166815b0486002dda1,0xad765685d203f1b834,0x2b73ad6b3afb675c9,0x5c08c2ea02e73ec2ce,0x8e665c2f711f22b21,0x87214f01818181018,0x8b2f5b751ab8860a06,0xd9f3c2b902a902a511,0x1760175815288c18b4,0xb45c6180017f817c0,0xf8e3d05f272169815f,0xd060c0acb37416a015,0xd90c2046183817d0e3,0x390b540b003ae7d0b4,0x8c30a16b218498c2fb,0x17e1f616b01608]) (by decide+kernel)
def stopd9_3:=stops 40 [0x2d17e6827cbfa468bf,0x5f881912fc98c417e2,0xffa082fc64c7f19310,0x64bf803f88805ff41,0x2bf2082fc3ec415e22,0xbf106825fe41bf208,0xf1035a5f85f8fe17e2,0x84105f89d882fc6b47,0x105780105f88505f,0x88185780105700105f,0xa6105fca105f4a105f,0xd8105f882c5fb2105f,0x7b105f88305fec105f,0x30c417e205fcbf1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 797 706 [0x8598c2fd11fd8ac923,0x85fc1230fce8618321,0x1a195537d4dcc35ed7,0x620061e061c33cd186,0x4df5c86246bc311318,0x31603150314158626,0xd9831a031903180317,0xafebb78faa6fa67dbc,0x31c350c6c87f21891,0xaf9beb9f063c6bc31d,0xcf34618f8a4d4c35,0x918b43223dd6190819,0xc94c73a19214eb8e1,0x75eb5ecdebe61a0c98,0xe0ca40ca00c9c0c88e,0x9d7c99460cac461951,0x68196136a7563159d7,0x11864606264995d619,0x3203310330032f032e,0xd00ccc479a2a6d6bc3,0xce00cdc0cd80cd40c,0xcec3b0ce81790ce4,0xf23171eac865c230cf,0x33f19e619f019e9af,0x9708c327031b3ac340,0xa201a181a101a084e1,0xbcbd41a381a301a281,0x50d20e7c8faddaa67d,0x2c276432e034a03490,0xc63f1b869a0698730d,0x467152cb41a782869,0x270d4c0d480d440d4,0xd600d5c0d580d540d5,0x40d700d6c0d680d640,0xbfaecf30d7c0d780d7,0x6a18a1ee64d3ecf3f3,0xef8682065e0beb8650,0xd8c0d880d840d80e6,0x365036405ddfe7afe,0xa18a9cc36803670366,0x406d26bd3fcd90d08b,0xed461b60f7d06d606d,0xe6f4edefa9b665ea7b,0x21948192018e018b1e,0x701b692c34303303eb,0x81b801b78cfb9bbe1b,0x86e806e63be1b901b8,0x7803770376037506fe,0xf962a6533ccdc37903,0xbbe6f2c37b3e86f43b,0x37f037e037d037c3e,0x70407026be59a14380,0xc3603c1c21cd187060,0x870c5c261c301c292,0x8c50e140db40d840d1,0xe280e240e205a1c39,0x710e1c681c601c59af,0x9972b187200a1c781c,0xd8f56439221c39126e,0x1b701b101ca1cc3933,0x2cd0b8c9872c072a0a,0x207307bacdf9f21cb9,0x28736532cd0734073,0x72a4b0d8c0d143a18c,0x4a30e780e74d787380,0x6efe0e840e800e7c3a,0x1a06f44b5419988d9e,0x3a403a303a211fd87,0x1e476b77b36cebc3a5,0x1d38f79874c33ae19f,0xea4675d6f21d41af46,0x35fcd90d405a6ad730,0xeb47be83ac03ab03aa,0x74433922a5d230eb80,0x5ee7ae1d78b53fcf68,0x440cd0fac8658739a9,0x3b0398730071c4b0d,0xed077c3b303b203b1,0xcb25076e7d0ed80ed4,0x4fc5df671c4e1a52ab,0x3b903b803a903a33df,0x6c3bd03bc03bb03ba0,0x18c9cc3c003bf03be0,0x86a4068c066a321928,0x88078607840782734f,0xc980c740c68e6f7d07,0xb01989f4fc5df0cac0,0x1c381c301a981a3819,0x3c603c513e1ce01cb0,0xb03ca03c903c803c70,0x3cf03ce03cd03cc03c,0x403d303d203d103d00,0x3af3bfcc3d603d503d,0x354033705d90cb4d4d,0xb82fcd90e640e3cefc,0x1ed81ed01ec81ec01e,0xcc9f5a7fcefebb3ee6,0x36bbe9f0d540ce067d,0xa0f7c0f78243dd03dc,0x8c6ceb86ac2d34aa5c,0xe90461f081f01af0e6,0x201f181f10b490ee00,0xe4f1bc50dec90ebc1f,0x3e61f292cd0726130e,0x5a68d230f9c0f98d7e,0xdd10e29bd9d70d5cfb,0x1e30fa80fa40fa05a1,0x7d66bc39025c015e15,0x3c1f69cc3ec0382118,0xd7f3e46b75e0e4c3bb,0xdf00dd4d436416dd9b,0x3c103bc3daf6519d0,0x1cdb28c3dc03d703cf,0xd87de0be7d2eb43ee3,0x3f31187e407e207e04,0xfa98d9bc34cebc3f40,0x28f5e1fc01fb81fb01,0x12f545f41b29cf167a,0x39f050e20a61be81bb,0xf080ef40ebc467a20c,0xf880f740f600f400,0xd87f407f23c35af0fa,0x34fbd6435836cbeac9,0xc1fe8c99187f807f67,0xbd4620001ff9cc3fe3,0xb8f5e9f67986b26dd7,0x83d125c2341ad1ccb8,0x1af323100497e]) (by decide+kernel)
def stopd9_4:=stops 40 [0x224bf1130bf4020bf,0xf2fe9082fc407597e2,0x5b885c5fb6105f8809,0x5f04005784005f8450,0x5f8418578400570400,0x5f844c5f84945f0494,0x5f84b05f842c5fb208,0x5e84145f84045e8404,0x10bf743f84745f8414,0x840a92fc204197e1ba,0x197e105fcbf082f65f,0x2fc24c2fd0042fc206,0xbf383f84385f84089,0x204c97e104b4bf090]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1283 827 [0xfc35b15e48fdbd7e3,0xc498c37e0377350d98,0x2011aff2be987400a1,0x3be1eecfa5a201936,0xe303de03d903d203c3,0xb78ecfaf6bfac3e903,0x80a08086bd1bdbd87,0xe9cd9d17d6bd4d880c,0x3a3176bd75d3f1d176,0x96debfade87ee080e0,0x78296a0d9c0fc35c05,0x788077e133b8c37f03,0x5f6c507be07b407a60,0x241020c7d66dbb62b,0xcbd435d39462051af1,0x2061e102c675e1ea02,0x77797a20708c40d35e,0xa3eb5bcb91993ecf34,0x70006f254541b41b64,0xe17afdf61d08287160,0xed81ea848780235bf7,0x5e20788fc1f501f201,0xeb7a208820818c3f73,0x1504140413041231a3,0x9746d1de51882c6bc4,0xc6435e149a0f580e44,0x6a7c39b31f31060105,0xcc405041935e1fc8b7,0x1c1910404620d820d1,0xb56a91420f1cc41d04,0xa16ed4f8b2d9e61af9,0x83e2364411040603f,0x842304221688420840,0x212977676f5de88487,0x4e8428042711884c72,0x4dba6fabec4292b1ab,0x61221511fda741d11b,0x85c3bc42d168858085,0x4dedd76533af085e0,0xef75d90d40f0862086,0x40433043219b4eb6dd,0xc021b821b1f4435043,0x6843b043a04391de21,0xded79dca10f410f0ac,0xef0e8cfb5a26d52b34,0x8220021f821f020f8,0x222822202218221022,0x8902655ce22382230,0xb50898089608940892,0x22781a88227022695,0xa608a47a588a232228,0x4552b1a471f88a808,0x8b23bc45804570456,0x2e969d08b808b608b4,0x308230022f84e22f02,0x11f88c608c4321a902,0xfa233823302328232,0x2358ef11a811a411a,0x8de08dc56342368236,0x808e608e408e208e00,0x8f008ee08ec08ea08e,0xe15b508f608f408f20,0x23f81a9823f023e823,0x182410240820f82400,0x58d79977da74242024,0x244024384e24302429,0x245898d6a24502448,0x480247824702468246,0x2249824901aa024882,0x7049604953ddf89283,0x9300b8ffcefd76449,0x49b26f6ad12681264b,0x77d3951fedebb24f8,0x280127c12781274127,0x204e251825102509e1,0x5a751fb21aa8252825,0xfb129c47cddd91298f,0x2a010f80e90366acea,0x6025582550b4912a41,0xc12b89b12b44c2bc25,0x627b5d912c00d5812b,0x2fec43f042a3d65509,0xbf2b44b404b32c2590,0x2a994625b025a9d6eb,0x3229bebca12e012dcb,0xa21f9bbb369d6b8972,0x25d82201efbb3a84b,0x4be2cea12f45b3625e,0x62608260097d784bf0,0x621d61ab8261826113,0x7f1bf6c5f6bb226282,0xb2a84c73ec4c611f37,0x7eeac5dba132066d3a,0x2c1328b09920b11042,0xe6a5f84cc3ac95be13,0x3794cfb967ec4cd059,0x4110810ac108046ac5,0x24e02c4851511c0115,0x4cf3c267025d82540,0x3fb1348649c4d104d0,0x9ac09aa5389a809a62,0xc8210151d09b009ae0,0xe626e026d88e26d026,0x5137c137817189ba0b,0x422313881384e44e01,0x88e208ac0886085808,0x952093a0930090c13,0xc609a6099209780964,0x9ce09cc09ca09c809,0x10951d09d409d209d0,0x77027688e276027582,0x409e26313c013bce62,0x9ec09ea09e809e609e,0xf904f811b3ebb89ee0,0xb13f0649c4fb04fa04,0x57044416a33629daaf,0x4d3049e0487047204,0x4004ba84ff04fe04fd,0x9140cbb14081404271,0x31775b2fd450505042,0x241420134c46283828,0x34271430142c142814,0x10b41088143c143814,0x64122011cc11601114,0x12f412cc12a8127c12,0x6f1444144010881328,0x14541450e628982891,0x8c828c028b828a2c63,0x4232d77f7228d04e2,0x45447404590446042e,0x9aa12f812ac1280122,0x7d8a38333ad5dc51b2,0x5a9aa14781474f09fa,0x9773ad08460a400a3e,0x928292029182910290,0x29482940293829302,0x970296829602958295,0xd292f522ddd5dd1f22,0x268122856223821781,0xa132c12fc12d012b01,0x9fc631599d6852f29a,0x53305320531198a600,0x8ea08b473585785340,0x6a4df4e1474bb89a80,0xaf561476c7714d8f0a,0xa70332fd453729e5b9,0xcd615e5a29c9f769d0,0xd8cda749d50a745295,0x7229f1f629e829e029,0xa50a7e09fe08ec08b6,0x40a8252f5cd8c2a014,0x6a18a8a0a880a860a8,0x7e6a1a151887ddf9a8,0x40b6a1ab7bec54719d,0x2508245823b822e022,0x750a900a7e7aee26a8,0x54b16cbc54a05492d3,0x9f98fd9d454d054c0,0x191540d7c8c54f054e,0x2a900cec5003ec551,0xa613ddd95a4da741ac,0x55605553c2aa12c50a,0x731fedfb1560645570,0x21ac82ac963bbb89ac,0x889275b3ee56da744b,0xbe156846246023c04,0x7d62809f6ceb8ab6,0x2af12c55d090d68157,0x45d044a2a4ab7dd154,0x4ad04a2048d04790,0xd705603c2af977644c,0xd34d23fec530051e04,0x61fddc562035b05612,0xa8aca0ac80ac65495b,0xa0578a2b394c56625f,0x56b056a3c2b497715,0x6936533ee79d76456c,0x36c1ddd9d715b8a62b,0xa3048e047a045e044b,0xe6cafb14548050204,0x1057036e5e1ae02b78,0x3bbb3efba5a8572057,0x15d815d415d0f0ae62,0x47b0911305b6e59d7,0x75fdddc4d804c1048f,0xc92c578090d7415dcb,0x8ec2bd828af47dea2b,0x45f044d043004243c,0x4ae04a4049009c47c,0x14d4147c4777e44c2,0xe2766a3af031524150,0x4791d4742be82be1f6,0x5fc15f83b938848069,0x160c1608160416001,0x620161c16181614161,0xa9d9a162c162816241,0x862067c2335e957a6d,0x9221388fa08c0089c0,0x6096a095e094a09360,0xa2c69c8b180998098,0xb80ab20aa40b1e0b1c,0x6940aee0ade0ac20a,0x18b240b22322c8151d,0x2c2316541650145933,0xd4879bbf918b2e138b,0x6111fd8b320b303369,0x2eec54a0520047e04,0x82ce02cd82cd04e1a5,0x323278fd9862cf02ce,0x254cfbeec1f92c93dd,0x2620249023f84889e6,0xf896d1d14c4b23e6ee,0x49c5a205a105a03c2c,0xf31690962d1959d236,0xb4e0b4c0b4a7d]) (by decide+kernel)
def stopd9_5:=stops 40 [0x8f8af08f8bf09a8bf,0xc216c97e13815ef86f,0x5c7f097085f840ab2f,0x832e5fc81fc2482fc2,0xaa0bf08b8bf6c10bf0,0xbf17d1fc5f5417e4d,0x11fca05417fa07fd0a,0x57a93a82fd4947f28,0x85780505700505f005,0x5fb2505fca505f281,0x5f82505e82505fd85,0xbf0c3505f8a505e8a5,0xe112a0bf5130bf40a0,0x146a2fc265417]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 722 1448 [0xae3b648feeefcedf99,0x76276719122ede3f0a,0xa3e6916a4a6959adb4,0x991a4fdf334b7bc4e4,0xa35ea3f77b268a58cb,0x1ba4757377282aecc5,0xb289dc919ded01a4df,0xbfcc87ff64480d2178,0xa2bebe98d46c500d23,0x1e51fb1246893a34a1,0xc791891a31af1d11d3,0x612513516b16f1203e,0x30e3246fa591a03485,0x2500d23be16afbab50,0x5545c57d33e8e1a968,0x1a4231971b1137779,0x9ccea382808b3daeef,0x31d497a2628a9a2de8,0x71871951af1bd1df1f,0x34dd72113114117517,0x77eb913f37703b464d,0x51615635685c7fefb2,0x484b3e8313bdb77c4f,0xa1d2e74cfbece87e03,0x5f474d4a39e930a2fe,0x405789ca276b9bbfd9,0xa23e811831247d77a2,0xff2f024b3ae0370622,0x2964a01c8f179c3012,0x49da2c2ac6ad0bfb51,0xfecef0220658ebbf2b,0x1dbd0d288500e478b6,0x801a4d7264d1443f70,0x5466935a5e2bc0f01b,0x39042edd20f362bec,0xddf9fb01b8e7a9bb24,0xd9dbfb01b82f7c3cf8,0x4a552d54bd500dc7b5,0xa5b0e6d51df493d26f,0x12228a2a28e806e0b6,0x5f18b18d10320a71cd,0x80dc1f8a8880826dc3,0xec5f7de07424634928,0x1b828717ec06e36cb,0x5ee806e228a87db675,0x91e531a4dba40a938a,0xa85d7d9232e4aee03,0xdea16a7d13f64c80d2,0xe951eb24e94f45dd58,0xb51fb3f64a1fb23197,0x1a29ebecbba5a6f51e,0x51ebd31e6efe1d7bca,0xf8934491ced5ef7d19,0xcddd9d091880d23246,0x3faa3f237c4055044f,0x5458501541894b4e7a,0xe34e38e3ca3e655b95,0xd23276ba2de24cff51,0x3f6ccba08a563b6480,0x9e452023036ee58fcb,0x6b4d8f2a5d9179341d,0xc8569d67ae58c5d72c,0xe0e8188096f24ca350,0x6d935190bc9a69aca3,0xc80e46ba3171eb9af6,0xf345fb64d01c85a5f6,0x64037050e2b3ae2b20,0x4a3f4c479d95a4c8bf,0xa54ae56818925b05de,0x968b2ef1b26b34d77a,0xa58f365de4eb92d379,0x5e6a311391fb955218,0x4d34d34d34d34d80f8,0x458ae22ece3abbd93,0xfad8b2364d66f7e862,0xe240a0096ed35dfaf1,0xebf9680e46bb2863f7,0xa474f022c9bca0892c,0x1503141722e3551e01,0xf56a86024a27e28a30,0x68f03523237929b246,0xc607a47c92b8ae8e3e,0x927aa1a0e84bc52453,0x988b88a38510548149,0x82a9cc614519ab4570,0x55460aa90a3171eb6f,0x79888bce84844cc53c,0x602a09188933777114,0xeccc79751073b4f902,0x933164bece998ad64b,0x6228d68b8d]) (by decide+kernel)
def stopd9_6:=stops 40 [0xb0c3f9e1f4f0fec07d,0xe1963f8e1dc70fe187,0xe08017a08017ec8017,0xfb0017e00517a00517,0xe02617e80017e00c17,0xf48017e03517e00817,0xa00f15ec0015ac0015,0x62bc21c015600f15,0x70029c7002bc0062ac,0xcaf0cb0057800a329c,0x5ec8015e98015e0053,0x5a08015e02c15e00b1,0x515a00515e0801]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1091 938 [0xca37cc28425099d9a7,0x98cf9850c6453cb16c,0xb8c6817fce655a8a31,0xdca5d987a8de31a829,0x999d0c6c17fcadcce8,0x839ccea1fa6699631b,0x8ec3718e818e42fc63,0x4c117ec8c7a4b18f01,0xc2ff99631f19a51b88,0x11cc6410640339a18f,0x8322028c7072321832,0x3239b46463eb34e322,0x6a1d43f4c922cb37e6,0x3241cfacdc4272d8ae,0x683260325832503248,0xca063f43278327032,0x32916c5731944976c5,0xb832b032a832a03298,0x259b8cb20cb063f432,0xa050aa1ea6465b065a,0x8fd4b1970b62b1fa10,0x8330032f832f032e9,0x344a77928350ed3233,0x660665066406630662,0xa0519a4e4668066706,0xa13bbc66c066b0dc66,0x1658cde0c8e0cdc0cd,0xeefd16889d41a87699,0xc2719c819c49633806,0x9dc19d819d419d019c,0x19ec19e819e419e01,0xf067e345a3719f419f,0xe34002e5d52c429067,0x331032e1a250c7c0a6,0x42a16dd74ce7943380,0x81a044757aecbdcba8,0x8833183241ce9f91a0,0x4ac684068326f18a33,0x410ace6a0d43b54b81,0x8aeda7ad1d5180c115,0xe73a49e68e3430342,0xa28a79a38d120d100d,0xc0d1a23f31a301a2c1,0x903320324831c1c8d1,0x200d1e4de31a004633,0xfb46040456042c398d,0x71a481a44da3439d68,0x58d491a541a501a4c4,0xc6c6b6fda34b9cd91a,0xb88c6730665064a398,0x92df6f1a60da343822,0x68739ada7d469a069,0x740666064b2dfb469b,0x116010b4dbcf18a8c6,0x608f9d495b6f18149b,0xf04d46671de32e832,0x3f9f3b34ed1a701a20,0xd3e2de558d3c0d3a7,0xd42331a18dad2d0d40,0xc9a23e69e9271aae78,0x2a5b4c519a0778cbc0,0x57cfc6e9de1e105b4c,0xe6a4e374ef1a601a24,0x335832f83271a1d0c6,0x60d446b90d62f433c8,0x20351848d1408ba078,0x6a5e3c9169cbe7ce35,0xc0660064f34bae45c2,0x6845e03c436c67a066,0xdf88c8e7d6491a2cc2,0xe463335fe748d0c5d8,0xdd4dfd19b4194018fc,0xa2e39634a83461ccd0,0x19f419441900179cb5,0x88c64105e7d77d523,0x2b5b7f62dbd4337833,0x7f4c8d4a739beb6f56,0x1901e284df98553952,0xc73b5e6d4303023202,0x6a8258d4e66d4df8d4,0xa46ac06ab06aa06a90,0xa940ae7646a50ded2a,0x465043303c609bf30,0xe0d5c4b1ab4cde8607,0x9035899bd0d60738d5,0x33ce35a835a0359835,0xdf435b85f8d6c4b3a5,0x6bb06ba258d720d705,0x686bf06be06bd06bc0,0x40a872991a94e737ce,0x66043403c708bf30a9,0xf0a1b041b009460804,0x362836212c6c306c22,0x43b4c8d4a1b8d8c17e,0xd9217e36403638a0d,0x496366036597850d94,0x3aa1b401b3c1b381b3,0x43503c808bf30a8df,0x44b1b44bc686090467,0x977cdf98da80da60da,0xa04680436141a86e9,0x1b5c1b589636a9f46,0x6d8eff31b681b641b6,0x6e9ce364035b036e03,0x3eb236f8358036f03,0x1b8c1b88963709b46e,0x61532a054354ef9bf3,0x23058234821b81e484,0xdce0dcc0dca0dc81,0x93d0dd60dd40dd20dd,0x1b829df1bb4963761,0xde00dde0ddc321e48,0x7a193d0de60de40de2,0xe0a1bdc1bd89637a83,0x46a0438140a86a8de,0x40df24b1be0c9e860c,0xa5d0dfa0df80df60df,0x8c2a4fea19a65de6f,0x32860d046b043903ca,0x81c041c001bfc1bf8d,0xc181c141c101c0c1c0,0xc241c201ae41c1ce71,0x2c6e1070b070a302a1,0x9be994387038683861,0xb02a30a93fa8669977,0xefd36846b043903cb0,0x303a1c441c40963878,0x160715071407130712,0x71a07190718071707,0xbbc71e071d071c071b,0xa61527f50cd335fd1b,0x420e404b1c7c0f302f,0xe4a0e480e460e440e,0x3cd06cc2a979bd0e4c,0x1c9c6460e046e043c0,0xc72b072a291ca41ca0,0xbfa38683719cc6bd39,0x1cb4e63961cec8e4e4,0x9c0d9834d7dffd1cb8,0xe3248c1e08de087a07,0xb23990398948e600e5,0x7f47350734398e6673,0x6b5b1cdc1cd810f829,0x73b073a0739091ce0,0xb541b441ab4ce2873c,0xf33ba1c3c1bf81be01,0x4a1cfc1cf81cf46471,0xbfc087e788cfa502a5,0xca1d08a47410740258,0xd145beb9c744074333,0xa3822914a18f31d181,0x281d24e63a41cecb23,0x9622004a050e4e7d1d,0xde874d295b1d301d2c,0x81d441d401d3c1d38c,0xc4b1d541d501d4c1d4,0x758398eae738e4e0ea,0xc43668535f7ff47590,0x1d6c1d68645ff04413,0xaf08fcc75d091d706b,0xd4c738d6c4a3af83,0x388037f83720ef8d8,0x20ec03239783940390,0xed73cad4e650ec40ec,0x8e008843bea0d3ab50,0x60e800e6c0c200c000,0x2c76407633e8eb40e9,0xbe3b403b383b303b29,0x3b603b5928ed40ed23,0x883b803b783b703b68,0x1dd01dcc47e63b903b,0x70006e51df1b201dd4,0x398039483909f47110,0x183bc83bc03bb83bb0,0x39b830883008238822,0xd03b483ad83a603a08,0x3bf03be83be03bd83b,0xce3c103c083c003bf8,0xfa3c28ef8f08323c19,0x9877c6c12dfacb1e18,0x358e447d1c481c041b,0x3902220efa815cf2ad,0xe201e1c1da4fa30902,0x3c583c51cf8f1e241,0xa477c78d078c2de358,0x398f200f1e7d1e381d,0xe465bc713070206e7,0x408e6088a0e620e54,0xe9a0e840e700c260c,0xf240f220eb8]) (by decide+kernel)
def stopd9_7:=stops 40 [0x8600af0060afd800af,0x4495e02615e80015e1,0x5784c802bc0102bc00,0xf0013e57d2005780d4,0x15ec8615e98615e006,0x15a08615f60615e30b,0x15e28615a28615e086,0xbc30c615e60615fb06,0x8448c2bc64c2bd00c2,0x9a8af0991857901857,0x78fe13e30afa430af1,0xa623f9a78fe6d23fa9,0xa517a0a517eca517e,0x128517b28517e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 891 1730 [0x37c8374036b1f4b9f5,0x7cba1e4ce7647031de,0x1e50e765df79d60d5f,0x25bbe9c7f31e541da8,0x64328f300f2e73c796,0xd1e6c08281e681e646,0xe25f38f3a0f380ec87,0x9407a107a0079f079,0xa06e906d73ef3c8dc4,0x38e640e560e083bc6f,0xbef3ac1abef975ec57,0x60eba0e9c0e860e723,0x1640f460f440f0e0ed,0xabca86fcaa647a4258,0xc731e9424afa92ea7a,0xa491db097e8f4e0f4,0xd81bf973ea4cbe71e2,0xc718070806fb06ea06,0x543d41ce047039207f,0x4ba9eaaf2ac1a9bff9,0xcec8e9e0e741ff2bea,0xaa1bf9ff963b683d49,0x4a0f581ff1eace7a47,0x2503d70cb847ad258f,0xc0fa3d798fefe3b381,0x7f23910298e71e801e,0x20e120df80dd60db27,0xe558357954392928e3,0xc483b7057d49753d55,0xec89748f6277fe7963,0x3da9cf9c7b4191ecc1,0xf1a1bf269af5fa3db0,0x3a812c92baa4aa9e6a,0xafaa86e13eb23b79ce,0x8f6e4be71d90dcab74,0x3760369044a2663b79,0x3ce034402ce123850,0xee00ea20e8a04f8,0xee03b2f98f620f540f,0x824aea91ea77a77d91,0xf4463ddf1ee4e71d4,0x83237183dd92fe8f74,0xfa3de9ce3b399750f7,0x36984a3cc7b707be09,0xa8393038e048dda3be,0x60e7615b52354ed405,0xd408c409a258f460ea,0xa23bc70c06fd06da06,0xd60d5e4d0f7e0e1a01,0xe013a5323aa039e178,0xe3e083c883c083b883,0x5cb1edcfa3e103d01c,0x8f8a7d1f10e7647c32,0x7de1437e451d02bc77,0x31e481e081dc81d547,0xc9c77bbe09e9cec9bf,0x398f8c6ac8f4a73cb1,0x281f24efc5c7c807c7,0xd07cc15f1f2c6b5b1f,0x8007d007cf07ce07c,0x77ecf875607d107270,0x18c0fa8358fa60fa4,0x3eb81259a8fac0faa,0x7d9231a67f2dae63ec,0xfb80fb6731f68d5964,0x63ef03ee9df81000b8,0xf083f0006283ef8d6b,0x3f283f203f183f103,0x8e7e77e06183f383f3,0x40fd2731fa0d408025,0x1faceffc36d6c8b8fd,0xf07ee15f1fb46b1fb0,0x1fc41fc0655bbfcc7e,0x1a43505a007c01fc8,0x242b2a41a5427e01e8,0xcc171fac1f741f481f,0x707f607f53bf1fd01f,0x563fd03fc9cc7f807f,0xfc1ff81ff41ff01fec,0xeff32008200420001f,0x2e4030402840204018,0xef03e983e5055d4814,0x8404040383fc83f603,0x68406040584050404,0xc902073ea407840704,0x1693bf2048172044e6,0x204c1fe46b8fe827f0,0xb1abbfce5f20542050,0xc82e40c03fc840b840,0x3e5855547d440d040,0xe040d83f683ef83ea,0xd356408b2efa373ea4,0xbfcc81e008b07fa081,0xe04a040f9df811635c,0x404161042104032add,0xbfd4823198fe80b904,0xe88270826082508243,0x7d507cc008b2eeaf1,0x28081307fb07ee07e0,0x905477e05912c82908,0xce60530afc75436d6c,0x4198ff82b1720b020a,0x3576d5bfcfa9b55481,0xa6ac8fc20f9a01e647,0x5c5be0799df8ffa105,0x106001e6105e6acf90,0xe12584188c814c014c,0x62a2e4191cd98fee77,0xd63d280531a904c106,0xf20541ff88e2aeca66,0x9cd920d097ab3e6d7b,0xbd0db5f7e2e41b041a,0x6e0ffe6a3f11dfabf1,0xea3fa1b95322ff7990,0xce01e901a80c41c1df,0x80007ef07e307d707,0xf9de72c837082e080d,0xa8fc82bf1a53241c9d,0x5c83b082825fe641d1,0xa6a3fb996d107833cc,0x641c041f0362fdf907,0xf941f3c178ce9addfe,0x5d0bbbc09a3bf20a41,0x18d323f303e8004597,0x40d84070400841f9,0xb90822bfdf904c6a42,0x92108efe5815e10700,0x9d022c211017210cd5,0xbe407840103f39df8d,0x46052114c7ceb90384,0x79e3211c679175fac8,0x84a084935c921205bb,0x261b45d7e40a0084b0,0xb2484d05d714dc9c64,0xaf5d9f2d675c7271ec,0xc84939f34fae42708e,0x14000d49e17378c577,0x9e2bb69472a6a2aae6,0x85208512927990a010,0xcc8560855085408530,0x4268ef90947242b88f,0x517573216421609bc6,0x6d2144eb47da545453,0xbc10ba10b810b610b4,0xb7ed217ce6cebea490,0x690a24515cf9c84635,0xa2735ba90c25bc8603,0x77d190965bf690c410,0x3d4dc4f516d6de78c5,0x12b6de5]) (by decide+kernel)
def stopd9_8:=stops 40 [0x4128bf9460bfd928bf,0x95a8bf9440bf9530bf,0x3f9578fe587fa528bf,0xc5fb24c4f8a58fe39a,0x5fa6145e824c5e824,0x44fa6205fa04c4fa63,0x45fb22c4fd24c4fa6d,0x5fb2145eb2045eb20,0x2fcffc7f642f65fb23,0x641265fb212d2fd910,0x27a5fb20eb2fc24c7f,0x2e27d93627c4f47f64,0x6f6414e57b20a72fd9,0x321c72bc29c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 649 988 [0x610a467945cfceacdd,0xbe16af5c86439e490c,0xaac9e7d24328e2140d,0x4b698aefcf2884819e,0x4c17a4d73f3da271b9,0xa62f3dd273da218021,0x4330490a8094416bcb,0x21e94c7922d3964338,0x22abdae8d92154128c,0x2158e76fbaf9a92140,0xaf18aefad171cb2178,0xb8d6f142b3b7f62bbf,0x1f181ccc2c66fa7c8b,0x3d76486829f28f1b26,0xf8e0e68122538afd5,0x9a88fec95eaa6c90d2,0x1b0a6435843503e403,0x1997ae4341f78f5f92,0xa438043798c86e086d,0x43998e990e47d90e20,0xd412c4f331e243a1d6,0x3f243b843b18c5d721,0x3c8783ef368fa90d45,0x73604a815eaa6f855,0xc21e821e42486f07c9,0xe6321f821f421f021e,0x392204deab1910010f,0x844184411368fcc86b,0x990e00f940e6e12254,0x808870886088508842,0x9b7ea8c86c05c74c88,0x87107cb073826c4aa0,0xe69e445844514c8890,0x843d04bab444606fad,0x488c5a644784470446,0x6039c844ade7ebf643,0xa98a448043e843903e,0x9a0e747d895a163d52,0xf6e5912410fc11220f,0xd90d023c644a044994,0xc89531eb7443d046d4,0x7ce15fad6ea6f9d7e1,0x8c8920887087f08730,0x602dcba852254a7263,0xd8a44803e7839d8489,0x25883e8039e058957,0x92254a644484440440,0x112e4ddbb444b029bd,0xafd0be1644c8c9130,0x8260fc643783e903a0,0x2701797ab69226c226,0x553f3d644f00f22742,0x284e56d2450044f9bd,0x4521cf5228c4722882,0x7d3074101e25904528,0x4e114c0a44b18c8700,0x7aa22a422a0e7ade91,0x3917ac8ac08ab08aa3,0x11c8af08ae08ad04f2,0xc6fb44591cc8b108b0,0x1d080789666f542912,0x2bd5bbd56321c41f50,0xf3d48b52de45a04598,0xd245b0e0791367df85,0x3019170116e0bccbd6,0x5444f14c87207d5074,0xe45d1b9503c8b916ee,0xeea2b37750ad48bb39,0xb3c0f1f581d1017965,0xd14b0a45e1d6c87c89,0x89f08970921cc1f5c1,0xa120fd7f90f915403c,0xaf99180117e117c117,0x9e62b37489721c8c13,0xbbd57d918411561d66,0xdea8e9130118811860,0xf601d1807896c518e3,0xa037aa179226021d01,0x8c118a117203c8ac08,0x9add0bbd56ac917811,0x2324165bdba4640463,0x1940bc9dd9299dcaa9,0xa2f3f7b95113211961,0x956ac8a46600f22f03,0x1d41f641d1c12dc3bb,0x522cc22b4228422642,0x5c114463648ce08cd0,0x645e9a91747d916811,0x6682e614b32624639d,0x445782ec94cec95ae4,0xc919c1190117c75dc3,0x59d9287273db250bae,0x1845f83785511604b1,0xc91940b8556dded446,0x97215ed4af50acec94,0x58845192c5e66f85d0,0x6e45d985d116a5ef44,0x727365a16591805ef4,0x77ad116477fafe3714,0x232ce6462046083]) (by decide+kernel)
def stopd9_9:=stops 40 [0x24a3f892962fcac47f,0xec87f0b51fc2d4b17e,0xa08b17a08b17f60b13,0xe80b13e60b17e28b17,0xc9627c8162fc224b13,0x2c4fd22c4fea2c4f84,0x447f1cf1fcacc7f09f,0x560bd0560bf0bd1bc5,0x40bfb060bfb028bd0,0xe907f4808bfb0b89fb,0xfed07f0d31fc106997,0x3fc6045f821ab2ff00,0x45c821092fc4dc7f8c,33]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 786 998 [0x550fb40e9014bf22d3,0x48d021c8cf37fa14d5,0x90e25d0ceff58d5fa1,0xeff42f246883ed83a4,0x846a0469936c91a443,0x56457bae2eff5ae46a,0x8d808d708d608cf21c,0xacef14c91b211a07bc,0xfb80e946f3450eaf50,0xd11b84391b611b47d8,0x50faec91bc7246e9bc,0x1aa11c211c011be61d,0x39bad33bcd0bf7aec9,0xeb75adf68537ecf439,0x84710290dc1bd937d9,0x9f6473047284720471,0x8ea08e905c64740473,0xc9b47d48da380aa7e4,0xec57a9f5a5723b023a,0xb48723901f741d2c12,0x791de0af66e923b823,0xa23c823c49b23c0873,0x4e7191e80af48f3380,0x80a23e023dc23d823d,0xcd1e1c5fc08db08d63,0x7811f411f26fb444b1,0x896318fbc0e984389,0xd9b3b23f023ec148e5,0x91fe701447f047e82b,0xc380ac62920212004d,0xc4bd26f80ab7ea8c8d,0x40af48e607df074d21,0x21e9f2482048182920,0x6090516f3f5de688d2,0x1c8723b8fb76a95c90,0xcde48482cbe9242024,0x239c1f801d38dea8a1,0x169ef54292142d23c0,0x7684c00b3aaab2b5aa,0x23c4242c1f841d3cb,0xc524382434176e9243,0x30424442440243c978,0x44823c81f881d40fb1,0xbe1fe48d508d019872,0x550e0f225ce7364c3e,0x83e29be6d90f91dc12,0x80897091f8c1d4457e,0x912090c08ff08f308e,0x97f646c86f244c3b8c,0x1d48fb13103792281d,0x4542428fbe0a851f90,0x6958c5e0aa5f0546f2,0x713149b245c37922c6,0x85fba782a1f941d4c8,0x81d50df28a1d6a3c62,0xa091929240024601f9,0x9bc91b25ef9429bc91,0x7e7075537ca3a48e02,0xb1d3e4902090108f40,0x74e45c6c987e807570,0xac04898c698add5924,0x448f848f047103f483,0xf51b63ac8c8a2639f6,0x488a64908490047183,0xe49192f52474c6b792,0xec4c80b1ac354d9e66,0x7092629924a12481bf,0x925412526314928092,0x5ad249047e649014fc,0x1fac1d68586a9f5f8,0x535a496049584c9239,0x58c92f092e31f5925a,0x9447e64909c9260707,0x9132424c824c4eb24,0x49994c8e507ec075b,0x102e3a649b049a849a,0x44ca092498b7f34649,0x649b847303f683ae0b,0x813e16b7924e424e0a,0xb2478462d324e87125,0x475d097124e73f59af,0x649d8496847383f70b,0xf65a24b0f75923a23c,0xfde5892839f3af83,0x1f05665926a125c11d,0x924d824bccaa892309,0xb8ba24f0e493b09370,0x58fe02b1d801a0c80e,0x33eb14c927811d67dc,0x75c5d127e127c127a,0x28612841282128053c,0x28c2b2514472510279,0x28e2be2eb9171fdf99,0x3dc5d4055ac55075c9,0x7f119c76106840622,0x799e02ad6288ec0878,0x96129412921290099e,0xb8c94d399298339b92,0xa0129e33f3c5d129c0,0x9e1c92a612a412a212,0xb8d5a3ed9520d71744,0x3b11b65483449e1c8,0xa9364aa1b652d7a3f9,0xcac7c92ac6d942b24a,0x133c133847cf874b76,0x13c1fcc54763068519,0x524ac23b4226821e42,0xc9c92b02a4ab98c567,0x901a18478c5d51b24a,0x3610f410a00fe82b1d,0x92b612b4125811dc11,0xbd348147649e9cd5a3,0xe51c925742570c7d3c,0xc1fd41d94e068524f8,0xf0354e9257c257821e,0xc89a47034ad1c96031,0xb08c8a43e03fb03b31,0x92c612c473b74f0344,0x9a675e69b24b202eac,0xc4d6d8fee2b1d9ca78,0xaf9a7149660965318b,0x1fe01da0a7d649f88e,0x5a0474e4b398c923bc,0x62304d309540940392,0x21441fe4d476906870,0x4b484ae02d3]) (by decide+kernel)
def stopd9_10:=stops 40 [0xf608bd0460bdd808bd,0x5e861822f410bf97a2,0xb041125e82985ea004,0x48117e083acbf0440b,0x2e2fdb022fc104f97f,0x65ea4045e8227f2f41,0xbd6808bd0568bd041a,0x10d597a0a06cbd0580,0x6e5ec6045e824012f4,0x7a08817208424bd042,0x209f2f69022f410759,0x2423f825c5eb6045e8,0x2f46947f9c3f9118fe,0xc3145e8bd8a2f4518,0x1530bd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 806 1672 [0xa40ff46a3b5054e8f9,0xd612d4722a3a716990,0x3c64b688fcc96c1192,0x7d085307fb158ed612,0x96e092d08f0089e08,0x3473b25c425c0e496f,0x14f8c973097239d5ef,0x9773925d8e64ba84ba,0xaf79a3b674764a098c,0xd812f412f2724bc0a8,0x1f992f6631518ff80e,0x5b2a01b025542508e5,0x321501ff4d476d0b2c,0xe84be14e4788290fc6,0x2fc00d80a4ae9af24b,0x81098029f18a4bf9a9,0x204c19cf3cd1c98209,0x90a747e64c2803204c,0x190aa0ffc2b1db8201,0x4c384c318c5019017,0xac94311f9f24c40036,0xd323c81ffc1dbc6ceb,0x894fca326282624c64,0x82000e63b8040f600d,0x4b823cc227c21fc215,0x262c262425f825e02,0x253ca7e498d1547263,0x97f09692933d06c83b,0x40083b888c52540e4,0xfd8bc931e131c0a440,0x4132263551c99011d3,0x92a223ab4e4c99c932,0x248f40802077229f5,0xd5307cc564a91f7265,0xd1c996099536b5b5ff,0x32e12b412ae2a4511c,0x704b184b008fc93301,0x99098b319302734e4b,0xc099b099a052640549,0x3e133c73a7e499d099,0x3e82d254c251c65593,0x2f347dad657fd42f58,0xfcc95b095815da4978,0x825bcdbce592ce0a8,0x813926502630262826,0x7e68c9a00146007700,0x60eec4d93446326844,0x4d184d11c80ee75900,0xd1e648b57403104d20,0x10410b01008338eee0,0x21346126211f211481,0x34c134a12801348010,0x504d48d3d1350134e1,0x704d688e4d604d584d,0x13626326c026bce64d,0xc41368136613641150,0x4db84db0cfc936a00,0x81346724dd04dc84dc,0x3781376010200c4134,0x247b84de98f9a3e589,0x50102137c134813467,0xfc7a4aa040283bc0d5,0x540062392704270026,0x4e184e108fcc20000,0x15026f82714c64e2,0x610b2100c2b1de41a4,0xe6126411f4114a110,0x9e9a9a47c938e138c0,0x807151de81a44cb16,0x3308fb08a60884085a,0x8c64e488fce9c9c809,0x27342730e49cb15272,0x8478c9ce11f992d823,0xa10b610102b1dec1a4,0x39e126811f8114e110,0x8e764e904e89c93a01,0x47c64e99c92e43de6,0x4eb9c93ac732754275,0x5707bcda4a3b2694c6,0xda3947249d909d8392,0xbd98c809077c09db09,0x9bf09a639277047e64,0xdf41a4cc7168e806c0,0xa44318c85c080a2df1,0xe115013bc13ba11fa0,0xd813b013c013be11e,0x8c2724c6293c413c20,0x279c27982794279027,0x6409e909e839e6df47,0x32003608fcc98500,0x32174202c563bf034a,0x9eb09ea318a03202e,0x5934e23f3e49ec006c,0xa647f040603bf8d157,0x539a7464f704f698c9,0x69cc780069509c009b,0x47f84550443842f040,0x684f084ec84e4049a8,0x904f888e4f804f784f,0xdb18c9f439f24f984f,0x108c9691ef34746764,0xe04464e084db9cf24f,0x8480029110101c0ff1,0x92724fb048533544fa,0xe4fc84fc18d193ee13,0xfe04fd84fd18f91fe8,0x11f59370728fcd1f24,0x4f5f34c901080f0782,0xb5138c137213fa23c6,0x15c734727fc27f8c6c,0x47e4a0009cf09ca299,0x4727e0280427bc2794,0x29cf92810280c2808,0x2b44e384dd1d650305,0x13966d1493608af36b,0x13dc13cc0a4a393a0,0x802d85393fa13f213e,0xb905b020401e10f00a,0x126a6e50405038c9d7,0x60505829bca0a3994,0xd39d14c03994e02a05,0x1dca62f2506803b8c,0x2ec941c32948e9c5a7,0xa0d2e1420141e3275,0x23e45a642f84089a8f,0x8500c80b4f565992d0,0x6405a640903c300ec,0x8284828440548e5198,0x67adbc52850284c083,0x4c1e1c1a60474e2d3,0xac651ddbf9d4521802,0x4b1758e9f2292f75d,0x806439a628a40a03c4,0xa620541e2462a]) (by decide+kernel)
def stopd9_11:=stops 40 [0xa2f4484517a283acbf,0xd51f145ece145e9118,0xeb2f4d2c517a34a28b,0xbd1413e5ed2145e8a0,0x1fe0747f14b8bd6c28,0x3fec12d2fc7547f403,0x982feb0ff58c17e56a,0x10ff08c17e3b23f8ec,0x47f0d9305faa0982fe,0x17e32a60bf2b71fc36,0x98d45f84c982fc4b4c,0xe8123f985c5fb6305f,0x3f9f68fe6863fa058f,0xbdea2fc5ec817e7de]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 606 2581 [0x95395b462ba29536f,0x8ba07141801cc01500,0x32d4ade68a1423806a,0x69ce980540d14b197,0x6dffa5103a301dc80c,0x52740e283803b82d3d,0x8a1017148e9facd04d,0xb571346fed428512e6,0xbd9a3169b8550656b4,0xaed1434b7f3d45a7ad,0xd52b40e28700320293,0xf318a29806405a705,0xe668a56f82aa94a245,0x54b52317997d48eee3,0x719b4f5b791acf5419,0x215d74d5128e9dbf51,0x6f3768a3263a649554,0x465ccd15828c97bae7,0x34ec13f285b7ad1468,0xccb1f34ef69c5e4b1b,0x66aa2af03ad3790a6f,0x573748d92e45a66a78,0x79a7169ba950cd6b51,0x169e7564d751d3159d,0x4d0c55435c87dc03d3,0x3b4e236ff963b2012e,0x24b926f46fc39551d7,0xbe04a04acb9e5ef87e,0xa139206cd7c791699,0x4f5d0d01187b1c3050,0x2844ee9b5a882affd,0xcb995ff37343f231cd,0x3688142639bd5c90b8,0x2302b1e4d023036ff9,0x21618212f5a50f2b10,0x18b6ab4a7722d357cf,0x71943c09b05656b379,0x61ef22b66ce5a026ce,0x40d32320978f204d8f,0x38dfada83f303f1030,0x2ec90160722d346a5d,0xb8aed283f41187e41b,0xb4cfd3914f854654ce,0x5ab2058074d728dd29,0x2503327e3c9a8c85c6,0xe980a3cf479e7cbe90,0xb9751ad57741fa92f4,0x9803f611fcf3599a2,0xf1a264573aa38aafa8,0x90bab2404c08f2dba4,0xa83f725f6d9d792c6c,0xe8a4229a3c9a3cab0,0xd5ba8f6ac3a37ec3f8,0x73e79d8b32e7b32474,0xc20f0e4419de7cbe93,0x146d397f1e8f99737e,0x642973d992c1521559,0x12441edf3d9a3379c,0xfa91aacca256d28c21,0xa0844569226f92315d,0x944ac79fc9b4cc4516,0xaa0250e79bf61fc8b4,0xa2812828491a0d54db,0x2e62cf3c0aa0999bc9,0xa08628fd6d5a1090b6,0xa03fa16cb291179e04,0x85d27f42812873c0a,0x3783742a99d782055,0x79f26e3d595af48ef9,0xdb7a537ca1946ece31,0xfece6b718bc97364b5,0xfe04a1d5c9bed15380,0xa88f795a6fa8a9e721,0x875e435810da175962,0x12cea2f320a]) (by decide+kernel)
def stopd9_12:=stops 40 [0xa723fa9b8ff485ecbf,0xf9f88fe5863f9568fe,0xf40d1fcb747f17f205,0x817e68a3f9188ff307,0x2fc2947f2271fc30c,0xacbfa83fa012d2fd01,0x2e27d03627f70fe803,0x1fd1fd03c7f2331fd0,0x96cc2fc84c2fcae47f,0x351fc54c7f0eb985f8,0x1240bf14d1fc75c7f2,0x40bf2df1fc225713e1,0x8ff484b4bf20b8bf6c,0x100]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 601 1022 [0xe45550b8aa669f5179,0x669c97415cb1786a37,0x9504150263669c57a6,0xa6a725d4566f2c5e7c,0xa985ce9c02aca83197,0x8b2ca850a84397a6e2,0x5431ca2669ca8629f9,0x2ed946e54382aa8ac5,0xca853195105392ec72,0x7705d6aa58ab03d14d,0xccc53d1d950a23d7c9,0xa07a43dc8a4bc05431,0x9514738ca890979082,0x318acad7a54598f99b,0x52a3825e8e4a8d0a8c,0x8a2eb543d29cf3954c,0x610560f4c122ad08f1,0x53d10580f4e0bc912f,0x63669cc547054582f2,0x8538abe0bc9520151e,0xa9c57a54893795512f,0x4152667345491bf517,0x53372a54e654a0c8ad,0xf6fd444896350ae15,0x24420b41ea418b8158,0xeace6897d29c90b052,0x30152e4bf50fca9637,0x6fd3af94f48fdb6795,0x17061ea824a9935fc7,0xf95225890c03e44904,0x9b0a9a097e11e54b1a,0x54e84cbb7ee98a9c0a,0x421540153e3254f14e,0x8f3eeb96a00954415,0xe6a3d58351831782b1,0x2434148933190cc105,0x4a1548154623e9f96a,0x5154e6ac954c153215,0x52632aa04795340bcb,0x5608f2aacd6e955415,0x6aa2aa025fc2ab4965,0xab00aaf192ab8e72f,0xab329cab2056a0ab1,0x956c156a156823ca99,0x10479f55ced5455b9a,0x219c20c01eb01a9010,0x393007248702912853,0xa7b550b4f52a7447d,0xd8ad6080a632ae42ae,0x810a9735dd28aba29f,0xa55c0554854d98fec9,0xc04062dfe7ba515760,0x6082a60d774abc6856,0xae4ab90aaa0a9c2df2,0x4abc2990620f5c7b47,0xf1a3d130673372af4e,0xc00abf31d3676f1e55,0x584532b049b2610e4a,0x81ebc3a2b69cf3d4c9,0xb9ea6752b0c261420c,0x660f6053e440701ce9,0x2b042af8a60e8f9310,0x90f8f626329ab6d1e6,0xf26bb4e9e4c2d39777,0x790680f664b1ec8f53,0xd8812632b10a7243c3,0x35372b182b1415d0f7,0xc98629c90f0dfccac7,0x3669cac90df2cac83e,0x7b429cdfc959615946,0x36597a56618fec9870,0xa83da848ae65388126,0x8a7d592b3446488041,0x10283e2a9cacf092b3,0x420d8d47b61915d0fb,0x5669f78e9c98839244,0xaeb2b34478cad025ea,0xc2b382b302b20d7ca5,0xd4ad1052624244820d,0x15eceb2b402b3c2b24,0xe3291b25690293144b,0xd30895083836c7b729,0x30ad411e325682928a,0x656b056a86deabacad,0x61b5f27bc262c22f4e,0x2b642b602b5c46c953,0x5961f256c28e99e75f,0xe01318117c73307fac,0xe628ef1952ee953813,0x89140de41c83dc1efb,0xf73145349f74f9e62,0xadc35372b6c2b68168,0x56e92c9140dfcc]) (by decide+kernel)
def stopd9_13:=stops 37 [0x7c2c47f4051fd50c7f,0xfaa28fe5063f84cae2,0xf0ebd45f8cf8fe80e3,0xfd0447f5da89f6da89,0xc7f2d51fc8747f4131,0x471fc6a47f3511fd4e,0x92e27e93627c6347f3,0xf2bb1fcb5c7f1651fe,0xe4723f84fae27c87c7,0x3f9a48fea3a3f8568f,0xf8fe12a3f91d8fe452,0x16d8fe2723fc0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 533 2782 [0x48d3fb37900ce734d9,0xaf25a9603214f9656f,0x4a60b714c0640ed494,0x94c8b407d8b3e230a4,0x8bce28dc9aa8e87fe4,0xc277994b2968c7f93c,0xbd8d68a21e91145a70,0xf337217972aaa4ac92,0xa4963e456496f388a4,0x2d4d5935758bcf488,0x564d458d916a046149,0x965ab3d648bcb9b553,0xc5a4a3a873663ba2e3,0xf3ed1a79816a16d16b,0x322816a0b601084540,0x700ed040c31f2281da,0xb74c1a31ed4ae3140f,0xf8c5022c217e456597,0x8b1ead3068c7b52a6,0x20dc40d25c1c4192e4,0xfc4d4a14dcb1f37412,0x11881812a0e30cd32d,0xfe28c5e557bccdc40e,0x1242581f23d462ed96,0xd5f658f915924f7a14,0x1f3f6298942927bd2b,0xaeacb6bc4ad466fccb,0x5e48c4a3de95ea756a,0xa0b7957565b42078b4,0x43ff2da46c97d85280,0x1323fc947c8aeb555d,0xb98013401a217d8820,0x87a3a98f549f34b0d0,0x89b5681347d90a068,0xa408a04d0068805502,0xa018607718154104f9,0x5e8df58565f4039020,0xe4039020998cbd4f97,0x7dd2c94ed51bf996a6,0xd3648de740720caaa6,0x2cb420a86f01b82c7c,0xf97ab406e0cbaa67e5,0x33569599d082c633b4,0x599523104cc6c852c5,0x6b2fac9462f2edd567,0x551d674422987eca59,0x6650a7e52cb405780,0xb32e8fba592b1b2055,0x20c09238fef91486af,0x6e3e69b204006e2eb8,0x553c67e52cb46e6fe6,0xc719be0c5690f5f666,0x4c7ce9f34164ac7ad2,0x1060c6cd3029837106,0x8baa08342de69e34f9,0xbac7d88366321a8df6,0xd52c54c8bae01341b8,0x969e38f6f2b4cbaa67,0x2ee020e98f91590268,0x50bd67cd2c3406186e,0x7c8aca389074093065,0xd4d9f54b150a6fccdc,0x48ac8c289094076065,0xae81b08ac9689d8f5a,0x64e81640a05906e2f3,0xdf68bb4083c7310742,0x884a3e6960ae7b45e4,0xe0c8bb601541d25444,0xa7d52c3405786e42e,0x51c645ff9da055066d,0x4b375]) (by decide+kernel)
def stop_d_9:=(((stopd9_0 ++ (stopd9_1 ++ stopd9_2)) ++ ((stopd9_3 ++ stopd9_4) ++ (stopd9_5 ++ stopd9_6))) ++ ((stopd9_7 ++ (stopd9_8 ++ stopd9_9)) ++ ((stopd9_10 ++ stopd9_11) ++ (stopd9_12 ++ stopd9_13))))
theorem stop_l_9:stopL9 stop_d_9:=(LevelN_append (LevelN_append (LevelN_append stopl9_0 (LevelN_append stopl9_1 stopl9_2)) (LevelN_append (LevelN_append stopl9_3 stopl9_4) (LevelN_append stopl9_5 stopl9_6))) (LevelN_append (LevelN_append stopl9_7 (LevelN_append stopl9_8 stopl9_9)) (LevelN_append (LevelN_append stopl9_10 stopl9_11) (LevelN_append stopl9_12 stopl9_13))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:557=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 37 [0xfe1763fc41fc2147f,0x40fe107f103f9a1fd5,0xe50fe306f0037801fd,0xfec0fe587f643fa61f,0x1fc50fa287f043e821,0xf17f1fc5ec7f303fec,0x2247f983fa01fc30c7,0x3f84c8fe25a3f901fc,0xe13e3fd21fc3ac7fd4,0x2e1fdb0f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=557) (nx:=stop_x_9) (stoph 1241 314 [0xb26e6a334c5a2379a7,0xd33aac3c9539a69bf9,0x5e3a1a734dd7234d34,0x5a66ea69a64511e344,0xd11b9233ea8bec4a9c,0xb4f534fda34e88de65,0x8cd38a8a9e996a6ad0,0x6751a7353246f237e6,0x5923ae8d1a2a7a629a,0x1671e69c5a7ab22d3d,0xa23ea8dcd466a35454,0x4f12269a69a6f234e0,0x69a86511a6a57445e3,0xcacc5946469a69a69a,0xcdd18a234d3524a369,0x414be9246844d34dfc,0x248c8d34d34d34d465,0x469a7e2a2511b4e51a,0x11a69bcd352ba2e66e,0xe8aa751e37e3ce240d,0x9a69a69a6f334d351a,0x891944d511a6a11446,0x4d56a8cc51bd8e08f8,0xa734d34d34d357da23,0x7123563a234d3483a2,0xbcd5ce8d37350448d8,0x4da7233e9946469a69,0x34dfccdd9458da37a4,0x8b2353e28c96a30a8d,0x99a69bae469a69a6b6,0x26a68d35b8a2369cdf,0xf1e645d15d46d5326f,0x3d4ef2f19919d1cb1c,0x5a3735de6f336591bb,0xd553bcd96d4517335a,0x688d7791a6bbe69a6e,0x2a2928c5a37e8f1a40,0x458471c72c7e47f44a,0x9a234d34d34d34d357,0x68d8a3ca904a45289c,0x6c18f68ba5447d732d,0x737e6469a69a69a69a,0xa91aa64de45a28c8da,0x119452514b5cccba3b,0x964f0d1bba955e245d,0x723791a69aecd1bccd,0xb19fb54d937e66a32a,0x69bd345d47ec9aa2ce,0xb1fd9bcb5d92fb2a64,0x7482d0aa1d1a6fd764,0xf894550dd177511d1c,0xde622ba306d428db8e,0x746c3f4513511a2c04,0x7c2d46c5548cd53942,0x1bca18a89a8d2a3453,0x1d451051a6e469a47d,0xa9c557a9937938a08c,0xc8fa3636a363ba4028,0xa548148f51188f364d,0x14df1e36e31cd17746,0xd764a3da290e88d331,0xbb24291bf5d9291e8d,0xd1a8ca9f026f34537e,0xd0ca4b6a9ad9446f11,0x546593146557d9c758,0xca9e337c26fad17d2b,0x37bf352cb1bf152cbe,0xa75d6953a34d606b92,0x8d3a936936a556966a,0x32e37e3cf9c48ea286,0xb99b9a8e42622ca2ee,0x37924654f2a51a69bc,0xd1a69a69b2ed11a6f3,0x2328a7a2ea8eca4733,0x8b18cb8d48e48f88f3,0xb4e69a69a69a6928a2,0x9a0a3791bf34653bd1,0x71465d1fb48e79a586,0xa9c5a7d6244d6a4ed1,0x3d3148de66a34919e6,0x3d11bcd192b8d0146d,0xfe249d14f46151ab48,0x4e469afa33639e3c23,0x8c8a3676a4a291aa35,0x3588b4c85a266b52b6,0xf4f3d50b4f524653c5,0x2a35c2ae45a646fe66,0x94e946f4e6c38a3359,0x3526f48d60aa734d37,0x2545354f345d51ab54,0x4f0a34a3863ee24251,0x3ab269b9b44d11a7e3,0x81aa068dd1da4f6b9f,0xaf3971e4de48cde72c,0x6d39b2cb9d3d094a23,0x4a3d7364de46e8cde6,0x1a7962d1946f1dd24f,0x285e4d378a51dd73a5,0xea967f52534a4d635d,0x93735191bcbaa9c28c,0x596337d3b588b8ebc7,0x9955d52ef54e6f9d2a,0x68d1db480d25954752,0xcc45272a995545ed6a,0x9b5e552146fb31369f,0x3d314b5a4e8a9c5a7a,0xa2a6f650b81e66e46d,0xf1246566d6a89bc9b5,0xab3e983ae69e8da374,0x68dda3e690da4e2958,0xa38e22d32da8c9aa3,0xfae45a3e8db3ea9cdf,0xa379bf33519b4f4ca8,0x5a2749f57dabd58d89,0x8d391946f33eb538ea,0xcf523237eb2cb1fde9,0x7d11bf99bd3f98b014,0xcb48153614e853bb4f,0x475151459517f468d1,0x789d8a58d98eb89034,0xd8d3bd4c9a41909489,0xa28e595348d3fae66e,0x8d537c68a82562c62f,0x68d528348ecea34ded,0xa9c92a379ab5cce9a9,0xf46fe72da469a3b3e8,0x6368e852966fcd1959,0x9233795390144c051,0xa476ad3734fcd7337c,0xa8dba3be90da482947,0x51dab44c50a5ed6332,0xa6e6e3148dfcd845cc,0xf7d326f2af68919539,0xafa8decaa5d291b814,0x11bf147b23fa32cb8a,0x5384dc52c4decaab,0xacaa5ce91b3f4dfd0b,0xb3468e2aade8f6a452,0x93ba522889fa14c4af,0x398d9956628f6c7fc4,0x85fb465232234e55cd,0x19bfd90a46fb3a8c44,0x7ab2ad4a24654e69bd,0x7cac6d4539154e09a3,0xde75d55947fd4bb529,0xac11a78fa4486a2a28,0x8aa6c91bf1d5952ed4,0x5d1a6ff6a752f958dc,0x1a78fb4488a30a8df6,0x8e3fb631372a79b1c5,0x34dec26e4563cc91a1,0x6169d1a159466f32a7,0xcc9a16d3a37af2957a,0xcad31e7f6247d15352,0x450c53c5545bc6a46b,0x6f37a0f84d]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:37=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=37) (nx:=stop_x_10) (stoph 23 314 [0xb0a34d2e288caa234d,0xd34d34d34d34d34d34,0x234]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 1535797226422026080
def wit : Circuit := ⟨[⟨.and,[2,1]⟩,⟨.or,[3,0]⟩,⟨.and,[6,7]⟩,⟨.or,[2,3]⟩,⟨.and,[4,0]⟩,⟨.or,[6,5]⟩,⟨.or,[7,11]⟩,⟨.or,[10,8]⟩,⟨.not,[13]⟩,⟨.and,[14,12]⟩,⟨.and,[9,15]⟩,⟨.not,[5]⟩,⟨.and,[17,10]⟩,⟨.or,[18,16]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 5) (p1 := 7) (p2 := 23) (p3 := 55) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128103__k14

theorem PEqualNP.Outside.V_meta_128103__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1535797226422026080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128103__k14.upper, PEqualNP.Outside.V_meta_128103__k14.lower⟩
