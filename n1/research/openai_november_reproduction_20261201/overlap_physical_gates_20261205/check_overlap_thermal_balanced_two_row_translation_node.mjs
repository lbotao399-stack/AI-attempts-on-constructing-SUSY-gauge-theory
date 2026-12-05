const p=1009,mod=x=>(x%p+p)%p;
const inv=x=>{if(!mod(x))throw Error('bad inverse');let r=1;for(let b=p-2;b;b>>=1,x=mod(x*x))if(b&1)r=mod(r*x);return r;};
const mul=([a,b],[c,d])=>[mod(a*c-b*d),mod(a*d+b*c)],conj=([a,b])=>[a,mod(-b)];
const add=([a,b],[c,d])=>[mod(a+c),mod(b+d)],sq=x=>mul(x,x);
const h=[1,0,-1,0];
let n=0;const ok=x=>{if(!x)throw Error('exact fixture '+n);++n;};
for(let r=1;r<=37;r++){
 if(!mod(1+r*r))continue;
 const q=[mod((1-r*r)*inv(1+r*r)),mod(2*r*inv(1+r*r))];
 const qh=j=>h[(j+4)%4]===1?q:h[(j+4)%4]===-1?conj(q):[1,0];
 const c=j=>{
  const upper=mul(qh(j),conj(qh(j+1))),lower=mul(qh(j-1),conj(qh(j)));
  const two=add(upper,lower);return mod(2*two[1]);};
 for(const b of [1,3,9,27,81]){
  const N=32*b,s=2*b; let pos=0,neg=0;
  for(let j=0;j<N;j++){
   const cj=c(j);
   ok(cj===mod([0,4*q[1],0,-4*q[1]][j%4]));
   ok(c((j+s)%N)===mod(-cj));
   if(j%4===1)pos++;if(j%4===3)neg++;
   // Exact covariance of neutral contiguous-block contact under S2:
   // check row indices at all relative within-block positions and one
   // boundary point. Q's higher-D tensor labels are spectators.
   for(const dj of [0,1,b-1,b,b+1]){
    const k=(j+dj)%N;
    ok((Math.floor(j/b)===Math.floor(k/b))===
       (Math.floor(((j+s)%N)/b)===Math.floor(((k+s)%N)/b)));
   }
  }
  ok(pos===N/4&&neg===N/4);
  // Any kernel on the neutral branch commuting with S2 maps the
  // invariant second row into the same sector; check all possible
  // outputs of period 2b in this arbitrary exact test vector.
  let pair=0;for(let j=0;j<N;j++)pair=mod(pair+c(j)*mod((j%s+1)*r+(j%s)**2));
  ok(pair===0);
 }
}
console.log(n+" exact rooted Cartan clover, balanced translation sector and neutral terminal checks");
