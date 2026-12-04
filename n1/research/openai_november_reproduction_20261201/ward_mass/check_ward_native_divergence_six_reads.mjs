// Deterministic BigInt replay of the SU(2) Haar/Wilson divergence identity.
import assert from 'node:assert/strict';
const key=(a)=>a.join(',');
const ex=(k)=>k.split(',').map(Number);
const zero=Array(8).fill(0);
const mono=(i)=>{let a=zero.slice(); a[i]=1; return new Map([[key(a),1n]]);};
const one=new Map([[key(zero),1n]]);
const add=(a,b,c=1n)=>{let r=new Map(a); for(let [k,v] of b){let w=(r.get(k)||0n)+c*v;if(w)r.set(k,w);else r.delete(k);}return r;};
const mul=(a,b)=>{let r=new Map();for(let [k,v] of a)for(let [l,w] of b){let x=key(ex(k).map((n,i)=>n+ex(l)[i])),t=(r.get(x)||0n)+v*w;if(t) r.set(x,t);else r.delete(x);}return r;};
const eq=(a,b)=>assert.equal(add(a,b,-1n).size,0);
const deriv=[
 [[1,-1],[0,1],[3,-1],[2,1]],
 [[2,-1],[3,1],[0,1],[1,-1]],
 [[3,-1],[2,-1],[1,1],[0,1]],
];
const D=(f,e,a)=>{let r=new Map();for(let [k,v] of f){let xx=ex(k);for(let i=0;i<4;i++){let n=xx[e+i];if(!n)continue;let [j,s]=deriv[a][i], y=xx.slice();--y[e+i];++y[e+j];r=add(r,new Map([[key(y),BigInt(n*s)*v]]));}}return r;};
const x=Array.from({length:8},(_,i)=>mono(i));
const qs=(e)=>x.slice(e,e+4).reduce((r,p)=>add(r,mul(p,p)),new Map());
for(let e of [0,4])for(let a=0;a<3;a++)eq(D(qs(e),e,a),new Map());
const V=x.slice(0,4).reduce((r,p,i)=>add(r,mul(p,x[i+4])),new Map());
function terms(f){let lap=new Map(), drift=new Map(); for(let e of [0,4])for(let a=0;a<3;a++){let df=D(f,e,a);lap=add(lap,D(df,e,a));drift=add(drift,mul(df,D(V,e,a)));}return [lap,drift];}
const fact=(j)=>{let a=1n;for(let i=2;i<=j;i++)a*=BigInt(i);return a;};
const dfac=(j)=>{let a=1n;for(let i=j;i>1;i-=2)a*=BigInt(i);return a;};
const F=fact(14n)*2n**16n; // divisible by 2^h(h+1)! for every h used below
function haarBothScaled(p){let out=0n;for(let [k,c] of p){let a=ex(k), v=c;if(a.some((j)=>j%2))continue;for(let e of [0,4]){let t=a.slice(e,e+4), h=t.reduce((r,k)=>r+k,0)/2;let b=2n**BigInt(h)*fact(h+1);assert.equal(F%b,0n);v*=t.reduce((r,k)=>r*dfac(k-1),F/b);}out+=v;}return out;}
const pows=[one];for(let i=1;i<=8;i++)pows.push(mul(V,pows[i-1]));
let cnt=0;
for(let f of [x[0],x[4],mul(x[0],x[4]),mul(x[2],x[6]),mul(x[0],x[0]),mul(x[1],x[6]),V,mul(V,V),mul(mul(V,x[0]),x[4])]){
 let [lap,drift]=terms(f);
 for(let n=0;n<=8;n++){
   const p=add(mul(pows[n],lap),n?mul(pows[n-1],drift):new Map(),BigInt(n));
   assert.equal(haarBothScaled(p),0n);
   cnt++;
 }
}
// Negative drift or same sign on the two terms must not pass: V has nonzero mean Laplacian under V-tilting.
const [lv,dv]=terms(V);
assert.ok(haarBothScaled(mul(V,lv))<0n);
assert.ok(haarBothScaled(dv)>0n);
assert.notEqual(haarBothScaled(add(mul(V,lv),dv,-1n)),0n);
console.log(cnt+' exact weighted-divergence Taylor identities, 6 tangent checks, and wrong-sign negative control passed');
