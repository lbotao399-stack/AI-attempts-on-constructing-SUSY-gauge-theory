// Exact rational replay of the dyadic witness. Run: node verify_b085_critical_dyadic_transfer.cjs
const abs=(a)=>a<0n?-a:a;
function gcd(a,b){a=abs(a);while(b){[a,b]=[b,a%b]}return a||1n}
function q(n,d=1n){if(d<0n){n=-n;d=-d};if(!d)throw Error('zero');const g=gcd(n,d);return [n/g,d/g]}
const add=(a,b)=>q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const mul=(a,b)=>q(a[0]*b[0],a[1]*b[1]);
const sub=(a,b)=>add(a,[-b[0],b[1]]);
const div=(a,b)=>q(a[0]*b[1],a[1]*b[0]);
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const sq=a=>mul(a,a), sum=a=>a.reduce(add,q(0n));
let checked=0;function ck(b){if(!b)throw Error(checked);checked++}
for(let J=1n;J<=64n;J++){
 const u=q(1n,2n**(J+3n)),l=[q(0n)],w=[q(1n)];
 for(let j=2n;j<=J+1n;j++){l.push(mul(q(2n**j),u));w.push(q(-1n,2n**j-1n))}
 const d=sum(w), w2=sum(w.map(sq)),Z2=sum(l.map(sq));
 ck(le(q(1n,3n),d));ck(le(add(q(1n,4n),div(mul(q(J+1n),u),d)),q(1n)));
 ck(le(q(1n,16n),Z2)&&le(Z2,q(1n,12n)));
 for(let j=0;j<l.length;j++){
  const err=sub(add(mul(l[j],w[j]),u),mul(u,w[j]));
  ck(err[0]===0n);
  if(j){
   ck(le(sum(l.slice(0,j+1).map(sq)),mul(q(4n,3n),sq(l[j]))));
   ck(le(div(sq(w[j]),w2),sq(div(mul(q(4n,3n),u),l[j]))));
  }
 }
 const proj2=div(sq(sum(l.map((x,j)=>mul(x,w[j])))),mul(Z2,w2));
 ck(le(sq(mul(q(J),u)),proj2));
 ck(le(proj2,mul(q(32n),sq(mul(q(J),u)))));
}
console.log(checked+' exact rational checks passed');
