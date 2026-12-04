// Exact modular replay of the one-link Grassmann reduction; not a gauge-ensemble computation.
const p=1009n, mod=x=>(x%p+p)%p;
const pow=(a,n)=>{let y=1n;for(a=mod(a);n;n>>=1n,a=mod(a*a))if(n&1n)y=mod(a*y);return y};
const inv=a=>{if(!mod(a))throw Error("zero");return pow(a,p-2n)};
const I=(a,b)=>BigInt(a===b);
const det=a=>{
 if(!a.length)return 1n;if(a.length===1)return a[0][0];
 return mod(a[0].reduce((s,v,j)=>s+(j%2?-1n:1n)*v*det(a.slice(1).map(r=>r.filter((_,k)=>k!==j))),0n));
};
const sorted=a=>a.reduce((s,x)=>s+x,0);
const comb=(l,n)=>n===0?[[]]:l.flatMap((k,i)=>comb(l.slice(i+1),n-1).map(z=>[k,...z]));
const ids=[0,1,2,3,4,5], sets=Array.from({length:7},(_,k)=>comb(ids,k)), split=(a,j)=>a.filter(x=>Math.floor(x/3)===j).map(x=>x%3);
const omit=a=>[0,1,2].find(k=>!a.includes(k));
const actual=(R,a,b)=>det(a.map(i=>b.map(j=>R[i][j])));
const reduced=(R,a,b)=>{
 if(a.length!==b.length)return 0n;
 if(a.length===0||a.length===3)return 1n;
 if(a.length===1)return R[a[0]][b[0]];
 const i=omit(a),j=omit(b);
 return mod((i+j)%2?-R[i][j]:R[i][j]);
};
let s=11, checks=0, projectorChecks=0;
const rng=()=>BigInt((s=(48271*s)%2147483647)%1009);
for(let pass=0;pass<64;pass++){
 const v=[rng(),rng(),rng()], V=mod(v.reduce((s,x)=>s+x*x,0n)); if(V===p-1n){pass--;continue;}
 const d=inv(1n+V), t=mod((1n-V)*d), x=v.map(y=>mod(2n*y*d));
 const sum2=mod(t*t+x.reduce((s,y)=>s+y*y,0n));if(sum2!==1n)throw Error("Cayley sphere");
 const X=[[0n,-x[2],x[1]],[x[2],0n,-x[0]],[-x[1],x[0],0n]];
 const R=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>mod((2n*t*t-1n)*I(i,j)+2n*x[i]*x[j]+2n*t*X[i][j])));
 if(det(R)!==1n||R.some((row,i)=>R.some((r,j)=>mod(row.reduce((s,v,k)=>s+v*r[k],0n))!==I(i,j))))throw Error("SO3");
 const block=(i,j)=>Math.floor(i/3)===Math.floor(j/3)?R[i%3][j%3]:0n;
 for(const L of sets)for(const a of L)for(const b of L){
   if(det(a.map(i=>b.map(j=>block(i,j))))!==mod(reduced(R,split(a,0),split(b,0))*reduced(R,split(a,1),split(b,1))))throw Error("exterior reduction");
   checks++;
 }
 const pm=(i,j,k,l,h)=>mod(h===0?I(i,j)*I(k,l)*inv(3n)
                    :h===1?(I(i,k)*I(j,l)-I(i,l)*I(j,k))*inv(2n)
                    :(I(i,k)*I(j,l)+I(i,l)*I(j,k))*inv(2n)-I(i,j)*I(k,l)*inv(3n));
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)for(let l=0;l<3;l++)for(let h=0;h<3;h++){
   let a=0n,b=0n;for(let m=0;m<3;m++)for(let n=0;n<3;n++){
     a+=R[i][m]*R[j][n]*pm(m,n,k,l,h);
     b+=pm(i,j,m,n,h)*R[m][k]*R[n][l];
   }
   if(mod(a-b))throw Error("irrep projector invariance");
   projectorChecks++;
 }
}
console.log({checks,projectorChecks});

// Directed frozen-staple benchmark at r=6 beta with beta=4 log 36.
const S=10n**55n, cv=n=>[BigInt(n)*S,BigInt(n)*S];
const fd=(a,b)=>{if(b<=0n)throw Error("interval denominator");return a/b-(a%b<0n?1n:0n)};
const cd=(a,b)=>-fd(-a,b);
const rat=(a,b)=>[fd(a*S,b),cd(a*S,b)];
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[1],-a[0]], sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const x=a.flatMap(i=>b.map(j=>i*j));return [fd(x.reduce((i,j)=>i<j?i:j),S),cd(x.reduce((i,j)=>i>j?i:j),S)]};
const id=(a,b)=>[fd(a[0],BigInt(b)),cd(a[1],BigInt(b))];
const div=(a,b)=>{if(a[0]<0n||b[0]<=0n)throw Error("positive division");return [fd(a[0]*S,b[1]),cd(a[1]*S,b[0])]};
let a=rat(5n,7n),r=cv(0);
for(let j=0;j<230;j++){r=add(r,id(a,2*j+1));a=mul(a,rat(25n,49n));}
r=mul(add(r,[0n,1n]),cv(96));
const x=id(r,2), y=mul(x,x);
function bes(d){
 let t=cv(1),b=cv(0);for(let j=1;j<=d;j++)t=id(mul(t,x),j);
 b=t;for(let j=1;j<=180;j++){t=id(mul(t,y),j*(d+j));b=add(b,t);}
 const tail=mul(cv(2),id(mul(t,y),181*(d+181)));return add(b,[0n,tail[1]]);
}
const c1=div(bes(3),bes(1)), c2=div(bes(5),bes(1)), square=mul(c1,c1);
const vals=[sub(cv(1),square),sub(c1,square),sub(c2,square)];
if(vals[0][0]<=0n||vals[1][0]<=0n||vals[2][1]>=0n)throw Error("native frozen contact");
console.log({r:r.map(String), contact:vals.map(v=>v.map(String))});