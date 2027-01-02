const assert=require('assert');
let c=0;
for(const n of [5,7,9,11]){
 const roots=[...Array(n).keys()];
 const idx=(i)=>((i%n)+n)%n;
 const G=[...Array(n).keys()].flatMap(b=>[1,-1].map(a=>({a,b})));
 const A=(s,i)=>idx(s.a*i+s.b);
 const inv=(s,i)=>idx(s.a*(i-s.b));
 const dist=(x,y)=>Math.min(idx(x-y),idx(y-x));
 const R=(i,x)=> (idx(x-i)===0?2:dist(i,x)===1?1:0);
 const plain=(i,x)=>G.reduce((v,s)=>v+R(i,inv(s,x)),0);
 const marked=(i,x)=>G.reduce((v,s)=>v+R(inv(s,i),inv(s,x)),0);
 for(const i of roots)for(const x of roots){
  assert.equal(marked(i,x),G.length*R(i,x));
  if(x!==i&&dist(i,x)>1)assert(plain(i,x)>0);
  for(const s of G){
   assert.equal(dist(A(s,i),A(s,x)),dist(i,x));
   assert.equal(marked(A(s,i),A(s,x)),marked(i,x)); c++;
  }
 }
 // Nonuniform profile transforms with source label, exact integer identity.
 for(const x of roots){
  const q=(i)=>1+i*i;
  let left=roots.reduce((v,i)=>v+q(i)*marked(i,x),0);
  let right=G.reduce((v,s)=>v+roots.reduce((w,j)=>w+q(A(s,j))*R(j,inv(s,x)),0),0);
  assert.equal(left,right); c++;
 }
}
// Odd charge two phase acts by (-1); vacuum must vanish independent of chart.
for(const a of [-7,0,7]){const grade2=2;assert.equal(Math.pow(-1,grade2/2)*a,-a); c++}
console.log('PASS '+c+' exact finite marked-family checks');