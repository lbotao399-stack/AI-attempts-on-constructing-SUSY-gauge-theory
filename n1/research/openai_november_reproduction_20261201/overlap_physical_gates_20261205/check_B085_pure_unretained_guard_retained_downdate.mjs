// Exact finite-field check of the original retained guard removal.
// Finite field checks algebraic formulas; positivity and gap are analytic.
const p=1009, m=x=>((x%p)+p)%p;
const inv=x=>{x=m(x);if(!x)throw Error("zero");let r=1;for(let j=p-2;j;j>>=1,x=m(x*x))if(j&1)r=m(r*x);return r;};
const tr=a=>a[0].map((_,j)=>a.map(r=>r[j])), diag=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));
const add=(a,b,c=1)=>a.map((r,i)=>r.map((x,j)=>m(x+c*b[i][j]))),sc=(a,c)=>a.map(r=>r.map(x=>m(c*x)));
const mul=(a,b)=>a.map(r=>tr(b).map(c=>m(r.reduce((s,x,j)=>s+x*c[j],0))));
const re=(a)=>sc(add(a,tr(a)),inv(2));
function inverse(a){let n=a.length,b=a.map((r,i)=>[...r,...r.map((_,j)=>i===j?1:0)]),d=1;for(let i=0;i<n;i++){let j=b.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;if(j!==i){[b[i],b[j]]=[b[j],b[i]];d=m(-d);}const x=b[i][i],s=inv(x);d=m(d*x);b[i]=b[i].map(v=>m(v*s));for(let k=0;k<n;k++)if(k!==i){let u=b[k][i];b[k]=b[k].map((v,l)=>m(v-u*b[i][l]));}}return [b.map(r=>r.slice(n)),d];}
const trig=t=>[m(2*t*inv(1+t*t)),m((1-t*t)*inv(1+t*t))],I=diag(1,1,1,1),I2=diag(1,1),Z24=[[0,0,0,0],[0,0,0,0]];
let checks=0,zero=0;
function eq(a,b){if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(m(a-b))throw Error("failure "+JSON.stringify([a,b,checks]));checks++;}
for(let t=0;t<=9;t++)for(let l=11;l<=17;l++)for(let k=2;k<=8;k++)for(let j=2;j<=7;j++){
 const [u,v]=trig(t),[w,z]=trig(l),[s,c]=trig(k),a=inv(j),e=inv(j+2);
 const D=[[u*u,0,u*v,0],[0,w*w,0,w*z],[-u*v,0,u*u,0],[0,-w*z,0,w*w]].map(r=>r.map(m));
 // First spin pair lies in the bad cell, second in its complement.
 const Q=[[c,s,0,0],[0,0,c,s]],Pt=tr(Q),P=mul(Pt,Q),F=add(I,P,-1),E=diag(1,1,0,0),Ec=diag(1,0);
 const A=add(D,P,a),BF=mul(mul(F,E),F),AE=add(A,E,e),AF=add(A,BF,e),R0=inverse(A),R=inverse(AE),RF=inverse(AF);if(!R0||!R||!RF)continue;
 if(!t)zero++;
 const [S]=R0,[T,dE]=R,[TF,dF]=RF;
 eq(mul(mul(Q,E),Pt),Ec);
 eq(mul(Q,BF),Z24);
 eq(add(E,BF,-1),mul(mul(Pt,Ec),Q));
 const M=mul(mul(mul(mul(Ec,Q),T),Pt),Ec),G=sc(mul(mul(Q,T),Pt),a),GF=sc(mul(mul(Q,TF),Pt),a);
 const Rinv=inverse(add(I2,M,-e));if(!Rinv)throw Error("downdate inverse missing");
 const [K,dK]=Rinv;
 eq(dF,m(dE*dK));
 const upd=mul(mul(mul(mul(mul(mul(T,Pt),Ec),K),Ec),Q),T);
 eq(TF,add(T,upd,e));
 eq(GF,add(G,mul(mul(mul(mul(G,Ec),K),Ec),G),m(e*inv(a))));
 eq(mul(add(I2,mul(GF,Ec),m(e*inv(a))),G),GF);
 eq(add(S,TF,-1),sc(mul(mul(S,BF),TF),e));
 eq(re(mul(mul(tr(TF),AF),TF)),re(TF));
}
if(zero<200)throw Error("D-zero cases");
console.log(checks+" exact identities, including "+zero+" singular fine-D, invertible-original-pivot fixtures");
