// Exact finite-field contact identities, including an exactly zero D band.
const h=1009,mod=x=>((x%h)+h)%h,inv=x=>{x=mod(x);if(!x)throw Error('zero denominator');let a=x,r=1;for(let n=h-2;n;n>>=1,a=mod(a*a))if(n&1)r=mod(r*a);return r;};
const tr=a=>a[0].map((_,j)=>a.map(x=>x[j]));
const add=(a,b,s=1)=>a.map((r,i)=>r.map((x,j)=>mod(x+s*b[i][j])));
const mul=(a,b)=>a.map(r=>tr(b).map(c=>mod(r.reduce((s,v,j)=>s+v*c[j],0))));
const diag=(...a)=>a.map((x,i)=>a.map((_,j)=>i===j?x:0));const I=diag(1,1,1,1),i2=diag(1,1);
const sc=(a,s)=>a.map(r=>r.map(x=>mod(s*x)));
const norm=(a)=>mul(tr(a),a)[0][0];
const inverse=(a)=>{let n=a.length,m=a.map((r,j)=>[...r,...r.map((_,k)=>j===k?1:0)]);for(let i=0;i<n;i++){let j=m.findIndex((r,k)=>k>=i&&r[i]);if(j<0)return null;[m[i],m[j]]=[m[j],m[i]];let t=inv(m[i][i]);m[i]=m[i].map(v=>mod(v*t));for(let k=0;k<n;k++)if(k!==i){let u=m[k][i];m[k]=m[k].map((v,l)=>mod(v-u*m[i][l]));}}return m.map(r=>r.slice(n));};
const trig=t=>[mod(2*t*inv(1+t*t)),mod((1-t*t)*inv(1+t*t))];
let checks=0,actualZeros=0;
const eq=(a,b)=>{if(Array.isArray(a)){a.forEach((x,i)=>eq(x,b[i]));return;}if(mod(a-b))throw Error('failed exact identity '+a+' '+b);checks++;};
for(let n=0;n<=8;n++)for(let l=10;l<=16;l++)for(let k=2;k<=8;k++)for(let j=2;j<=6;j++){
 const [u,v]=trig(n),[w,z]=trig(l),[s,c]=trig(k);
 const D=[[u*u,0,u*v,0],[0,w*w,0,w*z],[-u*v,0,u*u,0],[0,-w*z,0,w*w]].map(r=>r.map(mod));
 const Q=[[c,s,0,0],[0,0,c,s]],P=mul(tr(Q),Q),E=diag(0,1,0,1),L=diag(1,0,1,0),H=add(I,L,-1),al=inv(j),et=inv(j+1);
 const A=add(D,P,al),S=inverse(A),T=inverse(add(A,E,et));if(!S||!T)continue;if(!n)actualZeros++;
 eq(mul(Q,tr(Q)),i2);
 eq(add(D,tr(D)),sc(mul(tr(D),D),2));
 const C=sc(mul(mul(Q,S),tr(Q)),al),J=add(i2,C,-1);
 eq(mul(mul(Q,S),D),mul(J,Q));
 eq(mul(mul(Q,S),tr(D)),mul(mul(J,Q),add(sc(tr(D),2),I,-1)));
 const f=[[n+k+1],[l+j]],x=mul(T,mul(tr(Q),f)),right=mul(E,x),r=mul(L,mul(add(I,P,-1),right));
 eq(right,add(add(mul(H,right),mul(L,mul(P,right))),r));
 const y=mul(S,r),d=sc(mul(Q,y),al*et),p=sc(mul(P,y),al);
 eq(mod(al*et*et*mul(tr(r),y)[0][0]),mod(norm(d)+al*et*et*norm(add(r,p,-1))));
}
if(actualZeros<200)throw Error('missing exact original D zeros');
console.log(checks+' exact contact and decomposition checks, including '+actualZeros+' invertible-pivot exact D-zero fixtures.');
