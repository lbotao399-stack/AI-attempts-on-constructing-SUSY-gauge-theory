// Joint staple invariant Taylor coefficients against independent S^3 moments.
const F=1009,mod=x=>((x%F)+F)%F;
const mul=(a,b)=>mod(a*b),pow=(a,e)=>{let r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;};
const inv=x=>{if(!mod(x))throw Error("zero denominator");return pow(mod(x),F-2);};
const fact=Array.from({length:32},(_,i)=>i).reduce((r,i)=>[...r,i?mul(i,r.at(-1)):1],[]);
const IF=fact.map(inv);
const dot=(x,y)=>mod(x.reduce((r,s,k)=>r+s*y[k],0));
const ivol=a=>mul(pow(4,F-1-a),mul(IF[a],IF[a+1]));
const cache={};function partitions(n){if(!cache[n]){const p=[];for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++)for(let c=0;c<=n-a-b;c++)p.push([a,b,c,n-a-b-c]);cache[n]=p;}return cache[n];}
function moment(g){if(g.some(x=>x%2))return 0;let k=g.reduce((a,b)=>a+b,0)/2,v=inv(pow(4,k)*fact[k+1]);for(const r of g)v=mul(v,mul(fact[r],IF[r/2]));return v;}
function local(h,p,g){return mod(partitions(p).reduce((q,aa)=>q+mul(moment(aa.map((a,i)=>a+g[i])),aa.reduce((z,a,i)=>mul(z,mul(IF[a],pow(h[i],a))),1)),0));}
function direct(h,k,p,q,n){return mod(partitions(n).reduce((r,g)=>r+mul(g.reduce((z,a)=>mul(z,IF[a]),1),mul(local(h,p,g),local(k,q,g))),0));}
function recipCoeffs(p,q,n){if((p+n)%2||(q+n)%2)return[];
let a=(p+n)/2,b=(q+n)/2, dict=new Map([[0,[a,b,0,mul(ivol(a),ivol(b))]]]);
for(let j=0;j<n;j++){const map=new Map();const put=(a,b,c,z)=>map.set(c,[a,b,c,mod(z+(map.get(c)?.[3]??0))]);
for(const [a,b,c,v] of dict.values()){if(a*b)put(a-1,b-1,c+1,mul(v,4*a*b));if(c)put(a,b,c-1,mul(v,c*(2*a+2*b+c+3)));}
dict=map;}
return Array.from(dict.values()).map(([a,b,c,v])=>[a,b,c,mul(v,IF[n])]);}
const H=[0,0,0,0];
let t=17;const rnd=()=>{t=(Math.imul(t,1664525)+1013904223)>>>0;return t%10-4;};
const pairs=[[[1,0,0,0],[0,1,0,0]],[[1,2,0,0],[2,4,0,0]],[[3,2,1,0],H], ...Array.from({length:6},()=>[H.map(rnd),H.map(rnd)])];
let checks=0;
for(const [h,k] of pairs)for(let p=0;p<=5;p++)for(let q=0;q<=5;q++)for(let n=0;n<=6;n++){
 const [HH,KK,CC]=[dot(h,h),dot(k,k),dot(h,k)], vals=[HH,KK,CC];
 const f=(degree)=>mod(recipCoeffs(p,q,n).reduce((r,[a,b,c,v])=>{
 let powers=[a,b,c],coeff=v;for(let j=0;j<degree.length;j++){const e=degree[j];if(!powers[e])return r;coeff=mul(coeff,powers[e]--);}return r+mul(coeff,powers.reduce((z,p,i)=>mul(z,pow(vals[i],p)),1));
 },0));
 if(f([])!==direct(h,k,p,q,n))throw Error("invariant recurrence");
 checks++;
 if(p>0&&p+q+n<9){const idx=(p+q+n)%4, e=H.map((_,j)=>+(idx===j));
 const d=mod(partitions(n).reduce((r,g)=>r+mul(g.reduce((z,a)=>mul(z,IF[a]),1),mul(local(h,p-1,g.map((v,i)=>v+e[i])),local(k,q,g))),0));
 if(mod(2*h[idx]*f([0])+k[idx]*f([2]))!==d)throw Error("native mark derivative");checks++;}
}
console.log({checks,prime:F,fixtures:pairs.length});
