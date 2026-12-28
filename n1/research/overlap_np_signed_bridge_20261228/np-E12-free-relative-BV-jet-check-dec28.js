// Deterministic arithmetic fixtures for free relative BV local jets and gauge CE.
// All rank tests are over a prime field; maximal-rank plus exact chain identities
// gives matching lower ranks over Q (or Q(i)). Mathematical proofs are separate.
const P=1009;
const mod=x=>((x%P)+P)%P;
function inv(a){let r=1,n=P-2;a=mod(a);for(;n;n>>=1,a=mod(a*a))if(n&1)r=mod(r*a);return r}
const assert=(q,m)=>{if(!q)throw Error(m)};
function mons(n){if(n<0)return [];let a=[];for(let i=0;i<=n;i++)for(let j=0;j<=n-i;j++)for(let k=0;k<=n-i-j;k++)a.push([i,j,k,n-i-j-k]);return a}
const addexp=(a,idx)=>{let b=a.slice();b[idx]++;return b};
function matrix(nIn,dimIn,nOut,dimOut,terms){
  let src=mons(nIn),dst=mons(nOut),ix=new Map(dst.map((x,i)=>[x.join(","),i]));
  let cols=[];
  for(let a=0;a<dimIn;a++)for(let m of src){let c=new Map();for(let [aa,b,indices,z] of terms)if(aa===a){
      let e=m;for(let k of indices)e=addexp(e,k);let j=ix.get(e.join(","));
      if(j===undefined)throw Error("bad homogeneous degree");
      let row=b*dst.length+j,w=mod((c.get(row)||0)+z);if(w)c.set(row,w);else c.delete(row);
    }cols.push(c);}
  return cols;
}
function rank(cols){let pivots=new Map();
  for(let col of cols){let c=new Map(col);
    while(c.size){let i=Math.min(...c.keys()),v=c.get(i),piv=pivots.get(i);
      if(!piv){let u=inv(v);for(let [k,z] of c)c.set(k,mod(z*u));pivots.set(i,c);break}
      for(let [k,z] of piv){let r=mod((c.get(k)||0)-v*z);if(r)c.set(k,r);else c.delete(k);}
    }
  }return pivots.size}
let pRow=[],pCol=[],K=[];for(let i=0;i<4;i++){pCol.push([0,i,[i],1]);pRow.push([i,0,[i],1]);for(let a=0;a<4;a++)K.push([i,i,[a,a],1]);for(let j=0;j<4;j++)K.push([i,j,[i,j],-1])}
// exact polynomial chain identities independently by each entry:
function compose(A,B){let M=new Map();for(let[a,b,e,v] of A)for(let[c,d,f,w] of B)if(b===c){let k=[a,d,[...e,...f].sort().join(",")].join(":");M.set(k,(M.get(k)||0)+v*w)}return [...M.values()].every(v=>v===0)}
assert(compose(pCol,K)&&compose(K,pRow),"Maxwell chain");
const gauge=[];
for(let w=1;w<=10;w++){
  let dims=[mons(w-4).length,4*mons(w-3).length,4*mons(w-1).length,mons(w).length];
  let r0=rank(matrix(w-4,1,w-3,4,pCol)),r1=rank(matrix(w-3,4,w-1,4,K)),r2=rank(matrix(w-1,4,w,1,pRow));
  assert(r0===dims[0]&&r0+r1===dims[1]&&r2===dims[3],"gauge exactness "+w);
  gauge.push([w,...dims,r0,r1,r2,dims[2]-r1-r2])
}
let ii=0;for(let j=1;j<P;j++)if(mod(j*j+1)===0){ii=j;break}assert(ii,"complex root");
const s1=[[0,1],[1,0]],s2=[[0,-ii],[ii,0]],s3=[[1,0],[0,-1]],sig=[s1,s2,s3];
const G=sig.map(S=>Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=> a<2&&b>=2?mod(-ii*S[a][b-2]):a>=2&&b<2?mod(ii*S[a-2][b]):0)));
G.push(Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=>(a+2)%4===b?1:0)));
for(let u=0;u<4;u++)for(let v=0;v<4;v++)for(let a=0;a<4;a++)for(let b=0;b<4;b++){
 let x=0;for(let k=0;k<4;k++)x+=G[u][a][k]*G[v][k][b]+G[v][a][k]*G[u][k][b];assert(mod(x-(u===v&&a===b?2:0))===0,"Clifford")}
const dt=[];for(let u=0;u<4;u++)for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(G[u][b][a])dt.push([a,b,[u],G[u][b][a]]);
const dirac=[];for(let n=0;n<=7;n++){let r=rank(matrix(n,4,n+1,4,dt)),dim=4*mons(n).length;assert(r===dim,"Dirac injectivity");dirac.push([n,dim,r])}
// Gauge CE exact integer fixtures V=trivial plus adjoint, one site.
const eps=(a,b,c)=>new Set([a,b,c]).size<3?0:((a===0&&b===1&&c===2)||(a===1&&b===2&&c===0)||(a===2&&b===0&&c===1)?1:-1);
const pc=n=>{let m=0;for(;n;n>>=1)m+=n&1;return m};
function ghost(mask,a,create){let hit=(mask>>a)&1;if(create?hit:!hit)return null;return [mask^(1<<a),pc(mask&((1<<a)-1))%2?-1:1]}
function plus(M,key,v){let z=(M.get(key)||0)+v;if(z)M.set(key,z);else M.delete(key)}
function action(key,which){
 let out=new Map(),mask=key>>2,v=key&3;
 for(let a=0;a<3;a++){
  let t=ghost(mask,a,which==="d");if(t&&v)for(let k=0;k<3;k++){
   let f=eps(a,v-1,k);if(f)plus(out,(t[0]<<2)+(k+1),t[1]*f);
  }
 }
 if(which==="d")for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=b+1;c<3;c++){
   let f=eps(b,c,a),t=ghost(mask,a,false);if(!f||!t)continue;
   let u=ghost(t[0],c,true);if(!u)continue;let z=ghost(u[0],b,true);if(z)plus(out,(z[0]<<2)+v,-f*t[1]*u[1]*z[1]);
 }
 return out;
}
function after(M,which){let r=new Map();for(let [k,v] of M)for(let [l,z] of action(k,which))plus(r,l,v*z);return r}
let ce=0;for(let k=0;k<32;k++){
 assert(after(action(k,"d"),"d").size===0,"CE nilpotence");
 let x=after(action(k,"d"),"h");for(let[l,z]of after(action(k,"h"),"d"))plus(x,l,z);
 if(k&3)plus(x,k,2);assert(x.size===0,"CE contraction "+k);ce++;
}
console.log("Gauge rows [weight,c*,A*,A,dc,rank p, rank K,rank pT,H0]");
console.log(JSON.stringify(gauge));
console.log("Dirac [jet degree,dimension,rank] "+JSON.stringify(dirac));
console.log("PASS exact integer CE anticommutator and nilpotence "+ce+" basis vectors; Clifford and homogeneous ranks mod "+P+".");
