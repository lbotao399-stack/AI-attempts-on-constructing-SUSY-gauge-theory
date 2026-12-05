// Exact finite-field taper and contact replay; gap and locality are analytic.
const p=1009,m=x=>((x%p)+p)%p,iv=x=>{x=m(x);if(!x)throw Error('zero');let r=1;for(let n=p-2;n;n>>=1,x=m(x*x))if(n&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])),dg=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mm=(...a)=>a.reduce((u,b)=>u.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0))))),sq=a=>mm(tr(a),a)[0][0];
const I=dg(1,1,1,1),I2=dg(1,1),O=[[0,0,0,0],[0,0,0,0]];
function inv(a){let n=a.length,b=a.map((r,i)=>[...r,...r.map((_,j)=>i===j?1:0)]);for(let i=0;i<n;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;[b[i],b[j]]=[b[j],b[i]];const x=iv(b[i][i]);b[i]=b[i].map(v=>m(x*v));for(let k=0;k<n;k++)if(k!==i){let u=b[k][i];b[k]=b[k].map((v,l)=>m(v-u*b[i][l]));}}return b.map(r=>r.slice(n));}
const ci=t=>[m(2*t*iv(1+t*t)),m((1-t*t)*iv(1+t*t))];
let n=0,zeros=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("failed "+[a,b,n]);n++;}
for(let j=0;j<=8;j++)for(let k=10;k<=16;k++)for(let b=2;b<=8;b++)for(let h=2;h<=7;h++){
 const [u,z0]=ci(j),[w,z]=ci(k),[s,c]=ci(h),a=iv(b),e=iv(b+1),t=iv(b+h+2);
 const D=[[u*u,0,u*z0,0],[0,w*w,0,w*z],[-u*z0,0,u*u,0],[0,-w*z,0,w*w]].map(r=>r.map(m));
 const Q=[[c,s,0,0],[0,0,c,s]],U=tr(Q),P=mm(U,Q),F=add(I,P,-1),J=dg(1,0,1,0),H=add(I,J,-1);
 const A=add(D,P,a),G=inv(A),L0=inv(add(mm(tr(D),D),I,m(t*t)));if(!L0||!G)continue;
 const L=sc(L0,m(t*t)),B=mm(F,L,L,F),T=inv(add(A,B,e));if(!T)continue;
 if(j===0)zeros++;
 eq(mm(Q,B),O);eq(mm(tr(F),F),F);eq(mm(tr(mm(L,F)),mm(L,F)),B);
 eq(mm(H,L),mm(L,H));eq(mm(J,L),mm(L,J));
 const nu=[[h+j],[k+j+b]],x=mm(T,U,nu),r=mm(F,L,J,L,F,x),v=mm(B,x),w0=mm(F,L,H,L,F,x);
 eq(add(r,w0),v);
 const K=sc(mm(Q,add(G,T,-1),U),a);eq(mm(K,nu),sc(mm(Q,G,v),m(a*e)));
 const cr=mm(G,r),d=sc(mm(Q,cr),m(a*e)),pc=sc(mm(P,cr),a);
 eq(m(m(a*e*e)*mm(tr(r),cr)[0][0]),m(sq(d)+m(a*e*e)*sq(add(r,pc,-1))));
 const C=sc(mm(Q,G,U),a);eq(mm(Q,G,D),mm(add(I2,C,-1),Q));
 eq(mm(Q,G,F,H),add(mm(Q,G,H),mm(Q,G,P,H),-1));
}
if(zeros<100)throw Error("missing exact D-zero cases");
console.log(n+' exact taper/contact/hard-residual identities, including '+zeros+' exact D-zero regular-pivot cases');
