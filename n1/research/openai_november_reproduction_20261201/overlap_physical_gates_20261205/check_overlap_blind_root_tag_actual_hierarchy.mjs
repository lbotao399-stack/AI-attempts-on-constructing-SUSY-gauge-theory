// Exact native ternary hierarchy paths, two charge tags, and finite-field low Schur legs.
let n=0,seed=19;const r=()=>{seed=48271*seed%2147483647;return seed};
const ok=x=>{if(!x)throw Error("actual path/schur");n++};
for(let j=3;j<=8;j++){
const b=3**j,d=b/3,K=Math.floor(Math.sqrt(d));
for(let t=0;t<600;t++){
const end=Array.from({length:4},()=>r()%b);if(t%4===0)end[0]=d-1-r()%(K+1);if(t%4===1)end[0]=2*d-1-r()%(K+1);
const at=[0,0,0,0];let charge=0;
for(let stride=d;stride>=1;stride/=3)for(let mu=0;mu<4;mu++){
const next=at[mu]+stride*Math.floor((end[mu]-at[mu])/stride);
if(mu===0&&at.slice(1).every(x=>x===0))for(const boundary of [d,2*d])charge+=Math.max(0,Math.min(next,boundary)-Math.max(at[0],boundary-K));
at[mu]=next;
}
ok(at.every((x,i)=>x===end[i]));
const c=Math.floor(end[0]/d),near=[d,2*d].some(x=>end[0]>=x-K&&end[0]<x);
if(!near)ok(charge===c*K);
else ok(charge>=c*K&&charge<=(c+1)*K);
}
// If every site used only its top child charge, exact count weights each phase b/3.
const co=[0,0,0];for(let x=0;x<b;x++)co[Math.floor(x/d)]++;
ok(co[0]===co[1]&&co[1]===co[2]); // 1+ω+ω²=0 on either nontrivial charge.
}
const p=1009,M=x=>((x%p)+p)%p;
const inv=x=>{x=M(x);if(!x)throw Error("zero");let y=1,t=p-2;while(t){if(t%2)y=M(y*x);x=M(x*x);t>>=1}return y};
for(let j=0;j<1000;j++){
 const [D,B,C,H]=Array.from({length:4},()=>r()%p);if(!H)continue;
 const hi=inv(H),S=M(D-B*hi*C);if(!S)continue;
 const z=inv(S),A=[[D,B],[C,H]],Ai=[[z,M(-z*B*hi)],[M(-hi*C*z),M(hi+M(hi*C*z)*M(B*hi))]];
 for(let u=0;u<2;u++)for(let v=0;v<2;v++)ok(M(A[u][0]*Ai[0][v]+A[u][1]*Ai[1][v])===+(u===v));
}
console.log(n+" exact hierarchy/corrected Schur assertions");