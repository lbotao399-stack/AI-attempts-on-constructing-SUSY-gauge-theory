// Exact finite algebra / incidence replay, not a native field integration.
let count=0;
const chk=b=>{if(!b)throw Error("check "+count);count++;};
// Even cubic periodic boxes: choose one parity, then remove the root.
for(let n=4;n<=18;n+=2){
 const parity=(x,y,z)=>(x+y+z)%2===0 && (x||y||z);
 let k=0;
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let z=0;z<n;z++){
  if(!parity(x,y,z))continue; k++;
  chk(!parity((x+1)%n,y,z)&&!parity(x,(y+1)%n,z)&&!parity(x,y,(z+1)%n));
 }
 chk(k===n*n*n/2-1);
}
// Rational winding micro-fixture: stereographic parametrization of a quarter,
// then exact imaginary-unit rotations of the four quarters.
const pt=(l,j)=>[l*l-j*j,2n*l*j,l*l+j*j];
const rot=([x,y,d],a)=>[[x,y,d],[-y,x,d],[-x,-y,d],[y,-x,d]][a];
const sq=n=>n*n;
for(let L=4n;L<=32n;L++){
 const ring=[];
 for(let a=0;a<4;a++)for(let j=0n;j<L;j++)ring.push(rot(pt(L,j),a));
 let polar=0;
 for(let i=0;i<ring.length;i++){
  const [x,y,d]=ring[i], [u,v,e]=ring[(i+1)%ring.length];
  chk(x*x+y*y===d*d);
  chk((sq(x*e-u*d)+sq(y*e-v*d))*L*L<=4n*sq(d*e));
  if(2n*y*y>=d*d)polar++;
 }
 chk(polar*4>=ring.length); // O(1) fraction has order-one adjoint defect.
}
console.log(count+" exact separated-star and rational winding checks");
