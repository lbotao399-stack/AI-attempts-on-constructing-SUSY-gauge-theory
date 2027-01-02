// Exact rational diagnostics (integers scaled by common positive constants).
// D subset of union; check empty-mask triangularity and native duty inequality.
let n=0;
function eq(a,b){if(a!==b)throw new Error(a+" != "+b);n++}
function le(a,b){if(a>b)throw new Error(a+" > "+b);n++}
for(let U=1;U<64;U++)for(let A=U; ;A=(A-1)&U){let B=U^A;for(let D=U;;D=(D-1)&U){eq(((D&A)|(D&B)),D); for(let z of [1,2,7,100]){let w=d=>d?z:1;le(w(D),w(D&A)*w(D&B));if(!D)eq(w(D&A)+w(D&B),2)}if(!D)break;}if(!A)break;}
for(let z=1;z<100;z++)for(let R=0;R<20;R++)for(let F=0;F<15;F++)for(let e=0;e<8;e++){
// Scale E by 1/8; weighted force input z*F and relative E*R.
// Check integer clearing of exactly the single division.
let w=8*z*F+e*R;eq(w, z*(8*F)+e*R);
if(!F)eq(w,e*R);
// First/second log denominators 1-q represented by positive integers.
let d1=3,d2=5,c=4;
let num=8*z*F*d1+e*R*d1+8*c*R;
eq(num,w*d1+8*c*R);
le(num,8*z*F*d1+8*R*d1+8*c*R);
}
console.log(n+" checks passed");