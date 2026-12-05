const N=36,S=10n**120n,iv=(a,b=a)=>[a,b], cn=(a)=>iv(BigInt(a)*S),unit=iv(-1n,1n);
const fd=(a,b)=>{if(b<0n)return fd(-a,-b);let q=a/b;if(a%b<0n)q--;return q}, cd=(a,b)=>-fd(-a,b);
const min=a=>a.reduce((x,y)=>x<y?x:y),max=a=>a.reduce((x,y)=>x>y?x:y);
const lo=(a,b)=>iv(fd(a*S,b),cd(a*S,b)),add=(a,b)=>iv(a[0]+b[0],a[1]+b[1]),neg=a=>iv(-a[1],-a[0]),sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],t=a[1]*b[1],m0=p<q?p:q,m1=r<t?r:t,M0=p>q?p:q,M1=r>t?r:t;return iv(fd(m0<m1?m0:m1,S),cd(M0>M1?M0:M1,S));};
const sc=(a,k)=>{k=BigInt(k);return k>=0n?iv(k*a[0],k*a[1]):iv(k*a[1],k*a[0])};
const ldiv=(a,k)=>iv(fd(a[0],BigInt(k)),cd(a[1],BigInt(k)));
const div=(a,b)=>{if(b[0]<=0n)throw Error('nonpositive physical Fourier denominator');let q=a.flatMap(x=>b.map(y=>lo(x,y)));return iv(min(q.map(x=>x[0])),max(q.map(x=>x[1])))};
function atan(q){let a=cn(0);for(let j=0;j<96;j++)a=add(a,lo((-1n)**BigInt(j),(2n*BigInt(j)+1n)*(BigInt(q)**BigInt(2*j+1))));return add(a,unit)}
const pi=sub(sc(atan(5),16),sc(atan(239),4));
function trigSeries(x,odd){let sum=odd?x:cn(1),u=sum,square=neg(mul(x,x));for(let k=1;k<=65;k++){let a=2*k+odd;u=ldiv(mul(u,square),a*(a-1));sum=add(sum,u)}return add(sum,unit)}
const sg=k=>k<0?-1:1;
function trig(n,odd){n=((n%(2*N))+2*N)%(2*N);let s=1;if(n>N){n=2*N-n;if(odd)s=-s;}if(n>N/2){n=N-n;if(!odd)s=-s;}return sc(trigSeries(ldiv(sc(pi,n),N),odd),s)}
const cs=Array.from({length:2*N},(_,i)=>trig(i,0)),sn=Array.from({length:2*N},(_,i)=>trig(i,1));
const Cs=k=>cs[((k%(2*N))+2*N)%(2*N)],Sn=k=>sn[((k%(2*N))+2*N)%(2*N)];

function isqrt(x){if(x<0n)throw Error("sqrt negative");if(x<2n)return x; let g=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let h=(g+x/g)/2n;if(h>=g)return g;g=h}}
function sqrt(a){let l=isqrt(a[0]*S),h=isqrt(a[1]*S);return iv(l,h+1n)}
const pow=(a,n)=>{let z=cn(1);while(n>0){if(n%2)z=mul(z,a);a=mul(a,a);n=Math.floor(n/2)}return z};
const zero=()=>cn(0);

const sum=(n,f)=>Array.from({length:n},(_,i)=>f(i)).reduce(add,zero());
const one=cn(1), z=zero(); let b,a,fv; const plus=x=>x.reduce(add,zero());
const mm=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>f(i,j)));
function relevantMinors(){
 const sets=(order)=>order===0?[[]]:order===1?[[0],[1],[2]]:[[0,1],[0,2],[1,2]];
 const eq=(x,y)=>x.every((a,i)=>a===y[i]);
 const ve=(...j)=>[0,1,2].map(i=>j.filter(a=>a===i).length);
 const z0=[0,0,0],all=[];
 function desc(row,col,dir){
  if(row.length===0)return [[1,0,0,z0]];
  if(row.length===1){
   const i=row[0],j=col[0],v=[[2,0,0,ve(i,j)]];
   if(i===j)v.push([-2,1,0,z0]);
   else{const k=3-i-j;v.push([2*(i===(k+2)%3?1:-1)*dir,0,1,ve(k)]);}
   return v;
  }
  const a=3-row[0]-row[1],b=3-col[0]-col[1];
  return [[(a+b)%2?-4:4,0,0,ve(a,b)]];
 }
 for(let r=0;r<=2;r++)for(let s=0;s<=2;s++)
 for(const J1 of sets(r))for(const K1 of sets(r))for(const J2 of sets(s))for(const K2 of sets(s)){
  const memo=new Map();
  for(const [c,ss,bb,v] of desc(K1,J1,1))for(const [d,tt,ff,w] of desc(K2,J2,-1)){
   const ee=v.map((e,i)=>e+w[i]);if(ee.some(e=>e%2))continue;
   const degree=ee.reduce((a,b)=>a+b,0),w15=degree===0?15:degree===2?5:ee.some(e=>e===4)?3:1;
   const [n,k]=[ss+tt+degree/2,(bb+ff)/2],key=[n,k].join();
   if(k%1)throw Error("forbidden odd b power");
   memo.set(key,(memo.get(key)??0)+c*d*w15);
  }
  const nonzero=Array.from(memo.entries()).filter(([k,c])=>c).map(([k,c])=>[...k.split(',').map(Number),c]);
  if(nonzero.length)all.push({J:[...J1,...J2.map(j=>j+3)],K:[...K1,...K2.map(j=>j+3)],coeff:nonzero});
 }
 return all;
}


function oldAvg(X,weights){
 const gradient=mm(6,6,zero);let C0=zero();
 for(const {J,K,weight} of weights){
  const n=J.length;
  if(!n){C0=add(C0,weight);continue;}
  const cc=(rows,cols)=>{
   if(rows.length===0)return one;
   if(rows.length===1)return X[rows[0]][cols[0]];
   if(rows.length===2)return sub(mul(X[rows[0]][cols[0]],X[rows[1]][cols[1]]),mul(X[rows[0]][cols[1]],X[rows[1]][cols[0]]));
   return sum(cols.length,i=>sc(mul(X[rows[0]][cols[i]],cc(rows.slice(1),cols.filter((_,j)=>i!==j))),i%2?-1:1));
  };
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=J[i],b=K[j],v=sc(mul(weight,cc(J.filter((_,k)=>k!==i),K.filter((_,k)=>k!==j))),(i+j)%2?-1:1);
    gradient[a][b]=add(gradient[a][b],v);
    if(i===0)C0=add(C0,mul(v,X[a][b]));
  }
 }
 return [C0,gradient];
}
function newAvg(X,weights){
 const gradient=mm(6,6,zero);let C0=zero();

 const cache=new Map(),key=(r,c)=>r.reduce((s,k)=>s|(1<<k),0)|(c.reduce((s,k)=>s|(1<<k),0)<<6);
 const cc=(rows,cols)=>{
   const k=key(rows,cols),got=cache.get(k);if(got)return got;
   let v;
   if(rows.length===0)v=one;
   else if(rows.length===1)v=X[rows[0]][cols[0]];
   else if(rows.length===2)v=sub(mul(X[rows[0]][cols[0]],X[rows[1]][cols[1]]),mul(X[rows[0]][cols[1]],X[rows[1]][cols[0]]));
   else v=sum(cols.length,i=>sc(mul(X[rows[0]][cols[i]],cc(rows.slice(1),cols.filter((_,j)=>i!==j))),i%2?-1:1));
   cache.set(k,v);return v;
 };
 for(const {J,K,weight} of weights){
  const n=J.length;
  if(!n){C0=add(C0,weight);continue;}
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=J[i],b=K[j],v=sc(mul(weight,cc(J.filter((_,k)=>k!==i),K.filter((_,k)=>k!==j))),(i+j)%2?-1:1);
    gradient[a][b]=add(gradient[a][b],v);
    if(i===0)C0=add(C0,mul(v,X[a][b]));
  }
 }
 return [C0,gradient];
}

let seed=7,checks=0;
for(let j=0;j<19;j++){
 const rr=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return BigInt(seed%77)-38n;};
 const x=Array.from({length:6},()=>Array.from({length:6},()=>{const n=rr();return iv(lo(n,19n)[0]-1n,lo(n,19n)[1]+1n);}));
 const ps=relevantMinors().map(z=>({...z,weight:lo(rr(),29n)}));
 const u=oldAvg(x,ps),v=newAvg(x,ps);
 const zip=(a,b)=>{if(typeof a==="bigint"){if(a!==b)throw Error("memoized directed mismatch");checks++;return}a.forEach((u,i)=>zip(u,b[i]));};
 zip(u,v);
}
console.log({directedIntegerEndpointComparisons:checks});
